use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Zero, One};
use rand::Rng;

// --- 1. Define our "Point" types ---
#[derive(Clone, Debug)]
struct AffinePoint {
    x: BigInt,
    y: BigInt,
}

#[derive(Clone, Debug)]
enum EcPoint {
    Infinity,
    Affine(AffinePoint),
}

// A struct to hold the curve's 'a' parameter.
struct Curve {
    a: BigInt,
}

// --- 2. The Core of ECM: Modular Inverse (using num-integer) ---
// This function uses the Extended Euclidean Algorithm (extended_gcd)
// to find the inverse.
fn mod_inverse(a: &BigInt, n: &BigInt) -> Result<BigInt, BigInt> {
    // Calculate egcd(a, n) -> { gcd, x, y }
    // such that a*x + n*y = gcd
    let egcd = a.extended_gcd(n);

    // If gcd == 1, then a*x = 1 (mod n), so 'x' is the inverse.
    if egcd.gcd == BigInt::one() {
        // 'egcd.x' might be negative, so normalise to the positive representative in [0, n-1].
        Ok(((egcd.x % n) + n) % n)
    } else {
        // FAILURE IS SUCCESS!
        // The GCD is a non-trivial factor of 'n'.
        // We return this factor as an 'Err'.
        Err(egcd.gcd)
    }
}

// --- 3. Elliptic Curve Arithmetic (mod n) ---

/// Calculates R = P + Q
fn point_add(
    p: &EcPoint,
    q: &EcPoint,
    curve: &Curve,
    n: &BigInt,
) -> Result<EcPoint, BigInt> {
    match (p, q) {
        // P + Infinity = P
        (EcPoint::Affine(_), EcPoint::Infinity) => Ok(p.clone()),
        // Infinity + Q = Q
        (EcPoint::Infinity, EcPoint::Affine(_)) => Ok(q.clone()),
        // Infinity + Infinity = Infinity
        (EcPoint::Infinity, EcPoint::Infinity) => Ok(EcPoint::Infinity),
        
        // Main case: P + Q, where P=(x1, y1) and Q=(x2, y2)
        (EcPoint::Affine(p1), EcPoint::Affine(p2)) => {
            // Check for point doubling: P + P
            if p1.x == p2.x && p1.y == p2.y {
                return point_double(p, curve, n);
            }

            // Check for P + (-P) = Infinity
            // Check for P + (-P) = Infinity
            // This happens if x1=x2 but y1 = -y2 (mod n)
            if p1.x == p2.x && (((&p1.y + &p2.y) % n + n) % n) == BigInt::zero() {
                return Ok(EcPoint::Infinity);
            }
            // Calculate slope 'lambda'
            // lambda = (y2 - y1) / (x2 - x1)
            let numerator = &p2.y - &p1.y;
            let denominator = &p2.x - &p1.x;

            // This is a key step! We must invert the denominator.
            // If the inverse doesn't exist, mod_inverse will return Err(factor).
            let lambda = (numerator * mod_inverse(&denominator, n)?) % n;

            // Calculate new point R = (x3, y3)
            // x3 = lambda^2 - x1 - x2
            let x3 = lambda.pow(2) - &p1.x - &p2.x;
            // y3 = lambda * (x1 - x3) - y1
            let y3 = lambda * (&p1.x - &x3) - &p1.y;

            // Ensure results are positive modulo n
            // Ensure results are positive modulo n
            Ok(EcPoint::Affine(AffinePoint {
                x: ((&x3 % n) + n) % n,
                y: ((&y3 % n) + n) % n,
            }))
    }
}
}

/// Calculates R = 2P
fn point_double(p: &EcPoint, curve: &Curve, n: &BigInt) -> Result<EcPoint, BigInt> {
    match p {
        // 2 * Infinity = Infinity
        EcPoint::Infinity => Ok(EcPoint::Infinity),
        
        // Main case: 2 * P, where P=(x, y)
        EcPoint::Affine(p1) => {
            // Check for 2P = Infinity (if y=0, the tangent is vertical)
            if p1.y == BigInt::zero() {
                return Ok(EcPoint::Infinity);
            }

            // Calculate slope 'lambda'
            // lambda = (3*x1^2 + a) / (2*y1)
            let three = BigInt::from(3u64);
            let two = BigInt::from(2u64);

            let numerator = (three * p1.x.pow(2) + &curve.a) % n;
            let denominator = (two.clone() * &p1.y) % n;

            // Another key step! Invert the denominator.
            // If this fails, mod_inverse returns Err(factor).
            let lambda = (numerator * mod_inverse(&denominator, n)?) % n;

            // Calculate new point R = (x3, y3)
            // x3 = lambda^2 - 2*x1
            let x3 = lambda.pow(2) - two * &p1.x;
            // y3 = lambda * (x1 - x3) - y1
            let y3 = lambda * (&p1.x - &x3) - &p1.y;

            // Ensure results are positive modulo n
            Ok(EcPoint::Affine(AffinePoint {
                x: ((&x3 % n) + n) % n,
                y: ((&y3 % n) + n) % n,
            }))
        }
    }
}

/// Calculates R = kP (scalar multiplication) using double-and-add
fn scalar_multiply(
    p_start: &EcPoint,
    k: u64,
    curve: &Curve,
    n: &BigInt,
) -> Result<EcPoint, BigInt> {
    let mut result = EcPoint::Infinity;
    let mut temp = p_start.clone();
    let mut k_bits = k;

    if k_bits == 0 {
        return Ok(EcPoint::Infinity);
    }

    while k_bits > 0 {
        // If the last bit of k is 1, add 'temp' to 'result'
        if (k_bits & 1) == 1 {
            result = point_add(&result, &temp, curve, n)?;
        }
        
        // Double 'temp' for the next bit
        temp = point_double(&temp, curve, n)?;
        
        // Move to the next bit
        k_bits >>= 1;
    }
    Ok(result)
}

// --- 4. The ECM Stage 1 Algorithm ---

/// Tries to find a factor of 'n' using one elliptic curve.
/// 'b1_limit' is the smoothness bound.
fn ecm_stage1_one_curve(n: &BigInt, b1_limit: u64) -> Result<Option<BigInt>, ()> {
    let mut rng = rand::rng();
    
    // 1. Generate a random curve and starting point
    let x = BigInt::from(rng.random_range(1..1000u64));
    let y = BigInt::from(rng.random_range(1..1000u64));
    let a_param = BigInt::from(rng.random_range(1..1000u64));
    let p_start = EcPoint::Affine(AffinePoint { x: x.clone(), y: y.clone() });
    
    // 2. Derive 'b' from P and 'a'
    // 2. Derive 'b' from P and 'a'
    // b = y^2 - x^3 - ax (mod n)
    let b = (((y.pow(2) - x.pow(3) - &a_param * &x) % n) + n) % n;
    
    let curve = Curve { a: a_param };
    // 3. Check if the curve is singular (gcd(4a^3 + 27b^2, n) != 1)
    let four = BigInt::from(4u64);
    let twenty_seven = BigInt::from(27u64);
    let g = (four * curve.a.pow(3) + twenty_seven * b.pow(2)).gcd(n);
    
    if g > BigInt::one() && g < *n {
        println!("  Lucky find on curve singularity check!");
        return Ok(Some(g)); // Found factor!
    } else if g == *n {
        println!("  Bad curve (singular mod n), retrying...");
        return Err(()); // This curve is useless, try another.
    }

    // 4. Scalar multiplication: Q = kP
    let mut current_q = p_start;
    
    for p_i in primal_sieve::Primes::all().take_while(|p| *p <= b1_limit as usize) {
        let mut p_power = p_i as u64;
        while p_power.saturating_mul(p_i as u64) <= b1_limit {
             p_power = p_power.saturating_mul(p_i as u64);
        }

        match scalar_multiply(&current_q, p_power, &curve, n) {
            Ok(next_q) => {
                current_q = next_q; // Continue to next prime
            }
            Err(factor) => {
                // We found a factor during point_add or point_double!
                println!("  Factor found during multiplication by {}!", p_i);
                return Ok(Some(factor));
            }
        }
    }

    // 5. If we get here, this curve didn't find a factor.
    Ok(None)
}

// --- 5. Main function to run the factorisation ---

fn main() {
    // n = 70,211,867 = 8059 * 8713
    let n = BigInt::from(8059u64) * BigInt::from(8713u64);
    
    let b1_limit: u64 = 100;
    let max_curves: u32 = 100;

    println!("Attempting to factor n = {} (B1 = {})", n, b1_limit);
    println!("-------------------------------------------------");
    
    let mut factor_found = None;

    for i in 1..=max_curves {
        print!("Trying curve {}... ", i);
        match ecm_stage1_one_curve(&n, b1_limit) {
            Ok(Some(factor)) => {
                factor_found = Some(factor);
                break;
            }
            Ok(None) => {
                println!("No factor found.");
            }
            Err(_) => {
                println!("Singular curve, retrying.");
            }
        }
    }

    println!("-------------------------------------------------");
    match factor_found {
        Some(g) => {
            let other_factor = n / &g;
            println!("Success! Found factor: {}", g);
            println!("Other factor: {}", other_factor);
        }
        None => {
            println!("Failed to find a factor after {} curves.", max_curves);
            println!("Try increasing the B1 limit or the number of curves.");
        }
    }
}