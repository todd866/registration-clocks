//! Autonomous pair readout. Time only advances phases. No time, pair index,
//! frequency, schedule or counter is available to the local detector.
use std::collections::BTreeSet;
use std::f64::consts::{PI, TAU};

#[derive(Clone)]
struct Pair {
    p: u64,
    q: u64,
    a: f64,
    b: f64,
}
fn prime(p: u64) -> bool {
    if p < 2 || p.is_multiple_of(2) {
        return p == 2;
    }
    let mut d = 3;
    while d <= p / d {
        if p.is_multiple_of(d) {
            return false;
        }
        d += 2;
    }
    true
}
fn make(size: usize) -> Vec<Pair> {
    let mut used = BTreeSet::new();
    let mut out = Vec::new();
    let mut p = 1008u64;
    while out.len() < size {
        p += 1;
        if used.contains(&p) || !prime(p) {
            continue;
        }
        let z = PI / (out.len() + 8) as f64;
        let mut q = (p as f64 * (9.5 * z).exp()).ceil() as u64;
        while used.contains(&q) || !prime(q) {
            q += 1;
        }
        if (q as f64 / p as f64).ln() > 10. * z {
            continue;
        }
        used.insert(p);
        used.insert(q);
        let a = TAU * ((p * 71) % 997) as f64 / 997.;
        let b = a + PI / 9. * (out.len() as f64 * 1.37).sin();
        out.push(Pair { p, q, a, b });
    }
    out
}
impl Pair {
    fn phases(&self, t: f64) -> (f64, f64) {
        (
            self.a + (self.p as f64).ln() * t,
            self.b + (self.q as f64).ln() * t,
        )
    }
}

fn response((a, b): (f64, f64)) -> (f64, bool, bool) {
    let similarity = (b - a).cos();
    if similarity >= 0. {
        return (1., false, false);
    }
    let product = (1. + a.cos()) * (1. + b.cos()) / 4.;
    (product.max(1. + 4. * similarity), true, similarity <= -0.25)
}
fn read(bank: &[Pair], t: f64) -> (f64, usize, usize) {
    let mut z = 0.;
    let mut participating = 0;
    let mut full = 0;
    for p in bank {
        let (g, active, product) = response(p.phases(t));
        z += g.ln();
        participating += 2 * usize::from(active);
        full += 2 * usize::from(product);
    }
    (z, participating, full)
}
// Keep the first pair intact. Reduce the maximum influence of each later
// pair geometrically. The sum of all later influences is 1/2.
fn tapered(bank: &[Pair], t: f64) -> f64 {
    let mut value = response(bank[0].phases(t)).0;
    let mut weight = 0.25;
    for p in &bank[1..] {
        let r = response(p.phases(t)).0;
        value *= 1. - weight * (1. - r);
        weight *= 0.5;
    }
    value
}
fn main() {
    // 24*32 pairs suffice throughout. This allocation never changes.
    let bank = make(768);
    let mut control = 0.;
    let mut history = [0.; 4];
    let step = 1. / 256.;
    println!("motion,active,full,log_rate,clock_1,clock_4,clock_32,clock_infinite,clock_tapered");
    for k in 0..=24 * 256 {
        let t = k as f64 * step;
        if k > 0 {
            control += step * tapered(&bank, t - 0.5 * step);
            for (z, n) in history.iter_mut().zip([1, 4, 32, 768]) {
                *z += step * read(&bank[..n], t - 0.5 * step).0.exp();
            }
        }
        if k % 16 == 0 {
            let (r, d, f) = read(&bank, t);
            println!(
                "{t:.4},{d},{f},{r:.10},{:.12},{:.12},{:.12},{:.12},{control:.12}",
                history[0], history[1], history[2], history[3]
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn distinct_prime_band() {
        let mut ids = BTreeSet::new();
        for (i, p) in make(1024).iter().enumerate() {
            for v in [p.p, p.q] {
                assert!(ids.insert(v) && prime(v));
            }
            let gap = (p.q as f64 / p.p as f64).ln() * (i + 8) as f64;
            assert!((9. * PI..=10. * PI).contains(&gap));
            assert!((p.a - p.b).abs() <= PI / 8.);
        }
    }
    #[test]
    fn frozen_gap_control() {
        let mut bank = make(96);
        for p in &mut bank {
            p.q = p.p;
        }
        for t in [0., 2., 30., 1000.] {
            assert_eq!(read(&bank, t), (0., 0, 0));
        }
    }
    #[test]
    fn moving_block_and_tail() {
        let bank = make(1024);
        for n in 0..=24 * 32 {
            let t = n as f64 / 32.;
            let (z, d, f) = read(&bank, t);
            assert_eq!(read(&bank[..n], t), (z, d, f));
            assert!(z <= 3. - t && z <= 0. && d >= f);
            if t >= 2. {
                let m = t.floor() as usize - 2;
                assert!(f >= 8 * m);
                for p in &bank[8 * m + 16..12 * m + 16] {
                    assert!(response(p.phases(t)).2);
                }
            }
        }
    }
    #[test]
    fn exact_return_of_one_relative_phase() {
        let bank = make(32);
        for p in &bank {
            let period = TAU / (p.q as f64 / p.p as f64).ln();
            for k in [1., 100., 500.] {
                assert_eq!(response(p.phases(k * period)), (1., false, false));
                assert!(response(p.phases((k - 0.5) * period)).2);
            }
        }
    }
    #[test]
    fn taper_sandwich() {
        let bank = make(768);
        for k in 0..=384 {
            let t = k as f64 / 16.;
            let v = tapered(&bank, t);
            let first = response(bank[0].phases(t)).0;
            assert!(first * 0.5 <= v && v <= first);
            assert!(read(&bank, t).0.exp() <= v + 1e-14);
            assert!((tapered(&bank[..16], t) - v).abs() <= 2f64.powi(-16));
        }
    }
    #[test]
    fn refine() {
        let bank = make(128);
        let integral = |n: usize| {
            (0..4 * n)
                .map(|j| read(&bank, (j as f64 + 0.5) / n as f64).0.exp())
                .sum::<f64>()
                / n as f64
        };
        assert!((integral(256) - integral(4096)).abs() < 0.0001);
    }
}
