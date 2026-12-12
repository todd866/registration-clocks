//! Sample deterministic prime clocks. Each phase is assigned once.
//! Floating-point checks of exponential rates, not interval enclosures.
use std::f64::consts::{LN_2, TAU};
const P: f64 = 0.36;
const LOG4: f64 = 2.0 * LN_2;
type Orbit = Vec<(f64, f64)>;

fn orbit(n: usize, mut seed: u64) -> Orbit {
    let mut v = Vec::with_capacity(n);
    let mut primes = vec![];
    let mut p = 2usize;
    while v.len() < n {
        if primes
            .iter()
            .take_while(|&&q| q * q <= p)
            .all(|&q| !p.is_multiple_of(q))
        {
            primes.push(p);
            seed = seed.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            let theta = ((z ^ (z >> 31)) >> 11) as f64 * (TAU / (1u64 << 53) as f64);
            v.push(((p as f64).ln(), theta));
        }
        p += 1;
    }
    v
}
fn log_gate(w: f64, theta: f64, s: f64) -> f64 {
    2.0 * (0.5 * (w * s + theta)).cos().abs().ln()
}
// Integrate in log space. No underflow from multiplying many factors.
fn neg_log_mean(f: &[(f64, f64)], start: f64, n: usize, select_one: bool) -> f64 {
    let mut z = f64::NEG_INFINITY;
    for j in 0..n {
        let x = start + P * (j as f64 + 0.5) / n as f64;
        let terms = f.iter().map(|&(w, t)| log_gate(w, t, x));
        let v = if select_one {
            terms.fold(f64::INFINITY, f64::min)
        } else {
            terms.sum()
        };
        if v.is_finite() {
            z = z.max(v) + (-(z - v).abs()).exp().ln_1p();
        }
    }
    (n as f64).ln() - z
}
fn weighted_size(f: &[(f64, f64)]) -> f64 {
    f.iter().map(|&(w, _)| 1.0 + TAU / (w * P)).sum()
}
fn main() {
    println!("count,s,minus_log_mean,loss_per_gate,long_run_loss_per_gate,limit_per_gate,one_active_loss,quadrature_change");
    let f = orbit(1024, 19);
    for d in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] {
        let a = &f[..d];
        let t = LOG4 * d as f64;
        let loss = neg_log_mean(a, t, 4096, false);
        let control = neg_log_mean(a, t, 4096, true);
        let diff = (loss - neg_log_mean(a, t, 2048, false)).abs();
        assert!(loss <= weighted_size(a) * LOG4 + 1e-7 && control <= loss + 1e-7);
        println!(
            "{d},{t:.7},{loss:.7},{:.7},{LN_2:.7},{LOG4:.7},{control:.7},{diff:.3e}",
            loss / d as f64
        );
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn elementary_integral() {
        let w = 2f64.ln();
        let b = 0.7;
        let s = 1.4;
        let calc = (-neg_log_mean(&[(w, b)], s, 4096, false)).exp();
        let exact = 0.5 + ((w * (s + P) + b).sin() - (w * s + b).sin()) / (2. * w * P);
        assert!((exact - calc).abs() < 1e-9);
    }
    #[test]
    fn worst_phase_and_switching() {
        let mut f = orbit(20, 0);
        for (w, t) in &mut f {
            *t = TAU / 2.0 - *w * P / 2.0;
        }
        let full = neg_log_mean(&f, 0., 4096, false);
        let one = neg_log_mean(&f, 0., 4096, true);
        let size = weighted_size(&f);
        assert!(full <= size * LOG4 && one <= full);
        assert!(one <= 2. * (1. + size.ln()) + 0.01);
    }
    #[test]
    fn nested_and_frozen() {
        let f = orbit(20, 91);
        assert_eq!(f[..6], orbit(6, 91));
        for t in [0., 2., 10.] {
            let mut prev = 0.;
            for n in 1..=f.len() {
                let loss = neg_log_mean(&f[..n], t, 256, false);
                assert!(loss >= prev && loss <= weighted_size(&f[..n]) * LOG4);
                prev = loss;
            }
        }
    }
    #[test]
    fn underflow_control() {
        let f = vec![(0., 2.); 2000];
        let l = neg_log_mean(&f, 0., 256, false);
        assert!(l.is_finite() && l > 1000. && (-l).exp() == 0.);
        assert!((l + 2000. * log_gate(0., 2., 0.)).abs() < 1e-8);
    }
}
