//! One switch, fixed phases, distinct prime frequencies. Each row is a
//! separate calibrated window. Supports the analytic proof in SwitchWindow.
use std::f64::consts::PI;

const P: f64 = 0.36;

fn frequencies(count: usize) -> Vec<f64> {
    let mut primes = Vec::<usize>::new();
    for p in 2usize.. {
        if primes
            .iter()
            .take_while(|&&q| q * q <= p)
            .all(|&q| !p.is_multiple_of(q))
        {
            primes.push(p);
            if primes.len() == count {
                break;
            }
        }
    }
    primes.into_iter().map(|p| 0.5 * (p as f64).ln()).collect()
}

// Work on a unit interval so the shrinking first part cannot disappear
// between two sampling points. Use only the low-count integral in the solver.
fn first(w: &[f64], t: f64, n: usize) -> f64 {
    assert!(n > 0 && n.is_multiple_of(2));
    let eval = |i: usize| {
        let x = t * (i as f64 / n as f64);
        w.iter().map(|z| (z * x).sin().powi(2)).product::<f64>()
    };
    let middle: f64 = (1..n)
        .map(|i| {
            if i % 2 == 0 {
                2. * eval(i)
            } else {
                4. * eval(i)
            }
        })
        .sum();
    t * ((eval(0) + middle + eval(n)) / (3. * n as f64))
}
fn second(pairs: &[f64], x: f64) -> f64 {
    pairs
        .as_chunks::<2>()
        .0
        .iter()
        .map(|p| ((p[0] * x).cos() * (p[1] * x).sin()).powi(2))
        .product()
}

fn low_limit(b: f64, d: f64, h: f64) -> f64 {
    if d == 0. {
        return (-b).exp();
    }
    (((d * (2. * (h / d).ln() + 4f64.ln()) - b) / (2. * d + 1.)).min(0.)).exp()
}

struct Trial {
    count: usize,
    pool: f64,
    fraction: f64,
    ceiling: f64,
    ratio: f64,
    late_limit: f64,
}
fn trial(b: f64, d: usize) -> Trial {
    let target = P * (-b).exp();
    let n = ((b + 30.) / (25f64 / 9.).ln()).ceil() as usize;
    let freq = frequencies(d + 2 * n);
    let (w, pairs) = freq.split_at(d);
    assert!(
        2 * n > d
            && pairs
                .as_chunks::<2>()
                .0
                .iter()
                .all(|p| (p[1] - p[0]) * P <= 0.2)
    );
    let late_limit = (b + (n as f64) * (9f64 / 25.).ln()).exp();
    let pool = freq.iter().map(|z| 1. + PI / (P * z)).sum::<f64>();
    let ceiling = low_limit(b, d as f64, pool);
    let k = w.iter().map(|z| z * z).product::<f64>();
    let mut left = ((target / 2. / k).ln() / (2 * d + 1) as f64).exp();
    let mut right = P;
    assert!(left < right && first(w, left, 256) < target && first(w, P, 256) > target);
    // Approximate the first-piece-only cut. The exact theorem uses both pieces.
    for _ in 0..56 {
        let mid = (left * right).sqrt();
        if first(w, mid, 512) < target {
            left = mid;
        } else {
            right = mid;
        }
    }
    let late = (0..256)
        .map(|i| second(pairs, left + (P - left) * (i as f64 + 0.5) / 256.))
        .sum::<f64>()
        * (P - left)
        / 256.;
    let ratio = (first(w, left, 2048) + late) / target;
    assert!(late / target <= late_limit && late_limit < 1e-12);
    assert!((ratio - 1.).abs() < 2e-8 && left / P <= ceiling);
    Trial {
        count: freq.len(),
        pool,
        fraction: left / P,
        ceiling,
        ratio,
        late_limit,
    }
}

fn main() {
    println!("budget,low_count,pool,effective_pool,low_fraction,upper_fraction,observed_exponent,limiting_exponent,progress_ratio,late_ratio_bound");
    for d in [1, 2, 4] {
        for b in [32., 64., 128., 256., 512.] {
            let t = trial(b, d);
            println!(
                "{b},{d},{},{:.8},{:.10e},{:.10e},{:.9},{:.9},{:.12},{:.5e}",
                t.count,
                t.pool,
                t.fraction,
                t.ceiling,
                -t.fraction.ln() / b,
                1. / (2 * d + 1) as f64,
                t.ratio,
                t.late_limit
            );
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn check_quadrature() {
        let w = frequencies(1)[0];
        let exact = P / 2. - (2. * w * P).sin() / (4. * w);
        assert!((first(&[w], P, 512) - exact).abs() < 1e-15);
    }
    #[test]
    fn pair_gap() {
        let w = frequencies(1100);
        for p in w.as_chunks::<2>().0 {
            for j in 0..=20 {
                assert!(second(p, P * j as f64 / 20.) <= 9. / 25.);
            }
        }
    }
    #[test]
    fn small_phase_limit() {
        for d in [1, 2, 4] {
            let t = trial(512., d);
            let k = frequencies(d).into_iter().map(|x| x * x).product::<f64>();
            let slope = (2 * d + 1) as f64;
            let prediction = ((-512. + (P * slope / k).ln()) / slope).exp() / P;
            assert!((t.fraction / prediction - 1.).abs() < 2e-8);
        }
    }
    #[test]
    fn empty_roster() {
        assert_eq!(low_limit(2., 0., 10.), (-2f64).exp());
    }
}
