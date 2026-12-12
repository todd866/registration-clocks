//! Compare elapsed times by quadrature of the *two vector fields*. The Adler
//! integral is taken in angle and the power-law integral in state. Each gets
//! its own reset transformation of the same uniform variate. No fitted data.
fn integrate(lo: f64, hi: f64, velocity: impl Fn(f64) -> f64) -> f64 {
    // Simpson on log(position) resolves long passages near the bottleneck.
    const N: usize = 256;
    assert!(0.0 < lo && lo < hi);
    let h = (hi / lo).ln() / N as f64;
    let f = |i: usize| {
        let x = lo * (h * i as f64).exp();
        x / velocity(x)
    };
    let mut sum = f(0) + f(N);
    for i in 1..N {
        sum += if i % 2 == 0 { 2.0 } else { 4.0 } * f(i);
    }
    h * sum / 3.
}

// At nu=K=1, theta=phi-pi/2 moves at 1-cos(theta). The sine form
// avoids catastrophic cancellation when the reset is near zero.
fn adler(lo: f64, hi: f64, detuning: f64) -> f64 {
    integrate(2. * lo.atan(), 2. * hi.atan(), |theta| {
        detuning + 2. * (theta / 2.).sin().powi(2)
    })
}

fn power(lo: f64, hi: f64, p: f64) -> f64 {
    integrate(lo, hi, |x| x.powf(p + 1.) / p)
}

fn ratio(t: impl Fn(f64, f64) -> f64) -> f64 {
    t(0.125, 0.25) / t(0.25, 0.5)
}

fn paired(q: f64, n: usize) -> (f64, f64, f64) {
    // Equally spaced probability midpoints, not random participants.
    let (mut error, mut negative_control, mut eligible) = (0_f64, 0_f64, 0);
    for i in 0..n {
        let u = (i as f64 + 0.5) / n as f64;
        let x = u.powf(1. / q);
        let a = adler(x, 1., 0.);
        let b = power(u, 1., 1. / q);
        let c = adler(u, 1., 0.);
        error = error.max((a - b).abs() / (1. + b));
        negative_control += (c - b).abs() / (1. + b);
        // May only score both if they started at or below the first level.
        eligible += usize::from(x.max(u) <= 0.125);
    }
    (
        error,
        negative_control / n as f64,
        eligible as f64 / n as f64,
    )
}

fn main() {
    const N: usize = 4096;
    println!("quantiles_per_condition {N}");
    println!("mu   z_uniform   max_abs_diff_over_1_plus_wait   uniform_Adler_mean_error   ratio_Adler   ratio_flat   ratio_warped_flat   eligible_fraction");
    for q in [0.83, 0.76, 0.86] {
        let (err, control, eligible) = paired(q, N);
        let p = 1. / q;
        let a = ratio(|l, h| adler(l, h, 0.));
        let b = ratio(|l, h| power(l, h, p));
        // The observer tracks y=x^p. Convert y-levels back to physical x.
        let warped = ratio(|l, h| power(l.powf(q), h.powf(q), p));
        println!("{:.2}   {:.6}   {err:.4e}   {control:.6}   {a:.6}   {b:.6}   {warped:.6}   {eligible:.3}",1.+q,1.+p);
    }
    for d in [0., 0.001, 0.01, 0.1] {
        println!(
            "Adler excess detuning {d:.3}   ratio {:.6}",
            ratio(|l, h| adler(l, h, d))
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quadrature_vs_known_times() {
        for x in [0.0001_f64, 0.02, 0.3, 0.95] {
            assert!(((1. + adler(x, 1., 0.)) * x - 1.).abs() < 1e-7);
            for p in [0.5, 1., 1.2, 1.4, 2.] {
                assert!(((1. + power(x, 1., p)) * x.powf(p) - 1.).abs() < 3e-7);
            }
        }
    }

    #[test]
    fn equality_breaks_when_reset_is_held_fixed() {
        for q in [0.76, 0.83, 0.86] {
            let (err, control, eligible) = paired(q, 4096);
            assert!(err < 1e-7 && control > 0.1);
            assert_eq!(eligible, 0.125);
        }
    }

    #[test]
    fn calibration_and_detuning_matter() {
        let p = 100. / 83.;
        let a = ratio(|l, h| adler(l, h, 0.));
        let b = ratio(|l, h| power(l, h, p));
        let warped = ratio(|l, h| power(l.powf(1. / p), h.powf(1. / p), p));
        assert!((a - 2.).abs() < 1e-9 && (b - 2f64.powf(p)).abs() < 1e-9);
        assert!((a - warped).abs() < 1e-9);
        assert!(ratio(|l, h| adler(l, h, 0.01)) < a);
    }
}
