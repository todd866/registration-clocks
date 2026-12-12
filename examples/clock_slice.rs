//! Two decaying shear modes on a unit torus at their transverse crest.
//! Diffusivity 1/(2π)^2 gives decay rates one and four.
//! Only the observed x velocity enters this finite-difference divergence.
use std::f64::consts::TAU;
fn clock(s: f64, x: f64, a: f64) -> f64 {
    -((-s).exp() + a * (TAU * x).sin()).ln()
}
fn dx(f: impl Fn(f64) -> f64, x: f64, h: f64) -> f64 {
    (f(x + h) - f(x - h)) / (2. * h)
}
fn probe(s: f64, x: f64, a: f64, h: f64) -> [f64; 5] {
    let q = |y| dx(|t| clock(t, y, a), s, h);
    let mode = |k: f64, y: f64| (-k * clock(s, y, a)).exp();
    let residual = |k| dx(|y| q(y) * mode(k, y), x, h) / mode(k, x);
    let (d1, d4) = (residual(1.), residual(4.));
    let b = a * TAU * (TAU * x).cos();
    let denom = (-s).exp() + a * (TAU * x).sin();
    [q(x), d1, d4, (d1 - d4) / (3. * q(x)), -b / denom]
}
fn main() {
    println!("x,rate,defect_1,defect_4,recovered_slope,true_slope");
    for i in 0..=128 {
        let x = i as f64 / 128.;
        let [q, a, b, r, t] = probe(1., x, 0.05, 0.0001);
        println!("{x:.8},{q:.10},{a:.10},{b:.10},{r:.10},{t:.10}");
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn common_clock_control() {
        for s in [0.5, 1., 1.5] {
            let [q, a, b, r, t] = probe(s, 0.2, 0., 0.0001);
            assert!((q - 1.).abs() < 1e-9);
            assert_eq!([a, b, r, t], [0.; 4]);
        }
    }
    #[test]
    fn cancellation_and_recovery() {
        for s in [0.5, 1., 1.5] {
            for i in 0..=128 {
                let x = i as f64 / 128.;
                let [q, a, b, r, t] = probe(s, x, 0.05, 0.0001);
                assert!(q > 0. && a.abs() < 1e-7);
                assert!((r - t).abs() < 1e-6);
                if i == 0 {
                    assert!(b.abs() > 1.);
                }
            }
        }
    }
}
