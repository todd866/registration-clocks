//! Finite truncations of Registration.lean. A newly supplied common value
//! overwrites the mean, while the centred field is reflected or redrawn.
pub(crate) struct Rng(pub(crate) u64);
impl Rng {
    pub(crate) fn u(&mut self) -> f64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        (((x ^ (x >> 31)) >> 12) as f64 + 0.5) / (1u64 << 52) as f64
    }
}
fn weights(r: f64, n: usize) -> Vec<f64> {
    let normal = (1. - r) / (1. - r.powi(n as i32));
    (0..n).map(|i| normal * r.powi(i as i32)).collect()
}
fn center(w: &[f64], x: &[f64]) -> f64 {
    assert_eq!(w.len(), x.len());
    w.iter().zip(x).map(|(a, b)| a * b).sum()
}
fn write(w: &[f64], x: &mut [f64], u: f64) {
    let mean = center(w, x);
    for xi in x {
        *xi = u + mean - *xi;
    }
}
fn concentration(r: f64, n: usize, trials: usize) -> (f64, f64) {
    let w = weights(r, n);
    let mut rng = Rng(1930);
    let mut sum = 0.;
    for _ in 0..trials {
        let noise: f64 = w.iter().map(|v| if rng.u() < 0.5 { *v } else { -*v }).sum();
        sum += noise * noise;
    }
    ((sum / trials as f64).sqrt(), center(&w, &w).sqrt())
}
// The interval law is externally calibrated. Applying the quantile to
// the common centre yields the same clock for two opposite preparations.
fn collision(n: usize, ticks: usize) -> (f64, f64) {
    let w = weights(0.95, n);
    let mut rng = Rng(1024);
    let mut a = vec![0.5; n];
    a[0] += w[1] / 2.;
    a[1] -= w[0] / 2.;
    let mut b: Vec<_> = a.iter().map(|x| 1. - x).collect();
    let mut gap = 0.0_f64;
    for _ in 0..ticks {
        let u = rng.u();
        write(&w, &mut a, u);
        write(&w, &mut b, u);
        // log(1+T) avoids treating a huge, nearly equal wait as a large error
        let logwait = |x: &[f64]| -center(&w, x).ln() / 0.76;
        gap = gap.max((logwait(&a) - logwait(&b)).abs());
    }
    (gap, (a[0] - a[1]) - (b[0] - b[1]))
}
// Each concealed write reverses a relative phase. With the same binary
// trace a second system updates only on visible changes. Compare the sign
// of a release probe with the sign predicted by the visible count.
fn parity_score(n: usize, p: f64, trials: usize) -> f64 {
    let mut r = Rng(2012);
    let mut acc = 0.;
    for _ in 0..trials {
        let mut latent = 1.;
        let mut visible = 1.;
        for _ in 0..n {
            latent = -latent;
            if r.u() < p {
                visible = -visible;
            }
        }
        acc += latent * visible;
    }
    acc / trials as f64
}

pub(crate) fn report() {
    println!("\nGeometric weights. Independent unit-variance residuals conditional on a common coordinate.");
    println!("r      inputs    RMS simulated   RMS predicted   RMS infinite");
    for (r, n) in [(0.5, 32), (0.95, 512), (0.99, 2048)] {
        let (a, b) = concentration(r, n, 8000);
        println!(
            "{r:.2}   {n:5}       {a:.6}       {b:.6}        {:.6}",
            ((1. - r) / (1. + r)).sqrt()
        );
    }
    println!("\nRelease score vs visible parity, 8 underlying writes, 200000 trials");
    println!("detection  expected  measured  visible-only update");
    for p in [0.5_f64, 0.75, 0.90, 0.99, 1.] {
        println!(
            "   {p:.2}    {:.6}  {:+.6}      1.000000",
            (2. * p - 1.).powi(8),
            parity_score(8, p, 200000)
        );
    }
    for k in [8, 9] {
        let (d, h) = collision(256, k);
        println!("writes {k}, max gap in log(1+wait) {d:.2e}, local contrast on release {h:+.6}");
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn truncation_and_concentration() {
        for r in [0.5, 0.95, 0.99] {
            let w = weights(r, 2048);
            assert!((w.iter().sum::<f64>() - 1.).abs() < 1e-12);
            let (a, b) = concentration(r, 512, 4000);
            assert!((a / b - 1.).abs() < 0.06)
        }
    }
    #[test]
    fn every_off_diagonal_changes() {
        let w = weights(0.95, 16);
        for (j, &weight) in w.iter().enumerate() {
            let mut x = [0.; 16];
            x[j] = 1.;
            write(&w, &mut x, 0.4);
            for (i, v) in x.into_iter().enumerate() {
                if i != j {
                    assert!((v - 0.4 - weight).abs() < 1e-14);
                }
            }
        }
    }
    #[test]
    fn parity_detection() {
        for n in [0, 1, 3, 8, 9] {
            for p in [0.0_f64, 0.5, 0.75, 0.9, 1.0] {
                assert!((parity_score(n, p, 100000) - (2. * p - 1.).powi(n as i32)).abs() < 0.012);
            }
        }
    }
    #[test]
    fn invisible_difference_returns() {
        let (d, x) = collision(256, 8);
        let (e, y) = collision(256, 9);
        assert!(d.max(e) < 1e-11 && x > 0.09 && (x + y).abs() < 1e-13)
    }
}
