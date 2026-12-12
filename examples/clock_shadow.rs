//! A smooth history, its extremal two-channel prediction, and a delayed probe.
//! Sum the independent-sign ensemble by binomial multiplicity. No fitting.
const BASE: f64 = 0.76;
const H: f64 = 6.0;
const EPS: f64 = 0.001;

#[derive(Clone, Copy)]
struct Reading {
    x: f64,
    y: f64,
    total: f64,
}
impl Reading {
    fn measure(u: &[f64], v: &[f64]) -> Self {
        assert_eq!(u.len(), v.len());
        let dot = |a: &[f64], b: &[f64]| a.iter().zip(b).map(|(p, q)| p * q).sum::<f64>();
        let (a, b) = (dot(u, u), dot(v, v));
        Self {
            x: a - b,
            y: 2. * dot(u, v),
            total: a + b,
        }
    }
    fn minimum(self) -> f64 {
        self.x.hypot(self.y)
    }
    fn recover(self, later_y: f64, lag: f64) -> f64 {
        assert!(lag != 0.);
        self.x + (later_y - self.y) / lag
    }
}
fn survival(s: f64) -> f64 {
    (1. + H).powf(-BASE - s)
}

fn crossing(time: f64) -> Reading {
    Reading::measure(&[1., time], &[0., 1.])
}

// Relative binomial weights normalised from a mode. This avoids factorials,
// powers of two and starting the recurrence at an underflowing tail.
fn fair_counts(n: usize) -> Vec<f64> {
    let mut p = vec![0.; n + 1];
    let mid = n / 2;
    p[mid] = 1.;
    for k in (1..=mid).rev() {
        p[k - 1] = p[k] * k as f64 / (n + 1 - k) as f64;
    }
    for k in mid..n {
        p[k + 1] = p[k] * (n - k) as f64 / (k + 1) as f64;
    }
    let z = p.iter().sum::<f64>();
    for w in &mut p {
        *w /= z;
    }
    p
}
#[derive(Default)]
struct Ensemble {
    mean_square: f64,
    error: f64,
    proxy: f64,
    delayed_error: f64,
}
// Give one mode weight 'first', equal weights to the rest. Conditionally
// on k positive signs among the last n-1 coordinates, v has n-1 entries
// with magnitude sqrt(weight/2). Construct one representative of each
// group and carry its multiplicity into the sums.
fn ensemble(n: usize, first: f64) -> Ensemble {
    assert!(n >= 2 && first > 0. && first < 1.);
    let lag = 0.25;
    let rest = (1. - first) / (n - 1) as f64;
    let mut e = Ensemble::default();
    for (k, p) in fair_counts(n - 1).into_iter().enumerate() {
        for sign in [-1., 1.] {
            // Compress groups with identical signs into three orthogonal axes.
            let u = [
                (first / 2.).sqrt(),
                (k as f64 * rest / 2.).sqrt(),
                ((n - 1 - k) as f64 * rest / 2.).sqrt(),
            ];
            let v = [sign * u[0], u[1], -u[2]];
            let later = [u[0] + lag * v[0], u[1] + lag * v[1], u[2] + lag * v[2]];
            let r = Reading::measure(&u, &v);
            let z = Reading::measure(&later, &v);
            let mass = p / 2.;
            e.mean_square += mass * r.minimum().powi(2);
            e.error += mass * (r.total - r.minimum());
            e.proxy += mass * survival(r.minimum());
            e.delayed_error += mass * (r.recover(z.y, lag) - r.total).abs();
        }
    }
    e
}
fn main() {
    println!(
        "Synthetic first survival at H={H}, a0={BASE}, unit total. True S={:.8}",
        survival(1.)
    );
    println!("modes    weights      E[r^2]      E[gap]      E[upper S]   E[delay error]");
    for n in [2, 4, 16, 64, 256, 1024, 4096, 16384] {
        for (name, first) in [("equal", 1. / n as f64), ("half", 0.5)] {
            let e = ensemble(n, first);
            println!(
                "{n:5}    {name:5}        {:.8}  {:.8}  {:.8}     {:.3e}",
                e.mean_square, e.error, e.proxy, e.delayed_error
            );
        }
    }
    println!("\nSmooth crossing. Fixed lag 0.25.");
    println!("time     x          y          total      minimum    delay      true_S      upper_S");
    for i in -40..=40 {
        let t = i as f64 / 40.;
        let r = crossing(t);
        let s = r.recover(crossing(t + 0.25).y, 0.25);
        println!(
            "{t:+.3}   {:.6}   {:+.6}  {:.6}   {:.6}   {:.6}   {:.8}  {:.8}",
            r.x,
            r.y,
            r.total,
            r.minimum(),
            s,
            survival(r.total),
            survival(r.minimum())
        );
    }
    println!("\nWorst error among all eight endpoint noise patterns, +/-{EPS} per reading.");
    println!("lag       two_channel  bound       scalar      bound");
    for lag in [0.01, 0.05, 0.25, 1.] {
        println!(
            "{lag:.3}     {:.6}     {:.6}    {:.6}    {:.6}",
            worst_error(lag),
            EPS * (1. + 2. / lag),
            trace_noise(lag),
            EPS * (1. + 4. / lag.powi(2))
        );
    }
}
fn worst_error(lag: f64) -> f64 {
    let r = crossing(-0.25);
    let later = crossing(-0.25 + lag);
    let mut worst = 0f64;
    for i in 0..8 {
        let noise = |bit: usize| if i & (1 << bit) == 0 { EPS } else { -EPS };
        let noisy = Reading {
            x: r.x + noise(0),
            y: r.y + noise(1),
            ..r
        };
        worst = worst.max((noisy.recover(later.y + noise(2), lag) - r.total).abs());
    }
    worst
}

fn from_trace(lag: f64, x: [f64; 3]) -> f64 {
    assert!(lag != 0.);
    x[0] + (x[2] - 2. * x[1] + x[0]) / lag.powi(2)
}
fn trace_noise(lag: f64) -> f64 {
    let mut worst = 0f64;
    for i in 0usize..8 {
        let samples = std::array::from_fn(|j| {
            let noise = if i & (1usize << j) == 0 { EPS } else { -EPS };
            crossing(-0.25 + lag * j as f64).x + noise
        });
        worst = worst.max((from_trace(lag, samples) - crossing(-0.25).total).abs());
    }
    worst
}
#[cfg(test)]
fn two_states(lag: f64, t: f64) -> (Reading, Reading) {
    (
        Reading::measure(&[t - lag / 2., 1.], &[1., 0.]),
        Reading::measure(&[lag / 2., 0.], &[0., 0.]),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    fn close(x: f64, y: f64) {
        assert!((x - y).abs() < 1e-11, "{x} != {y}");
    }

    #[test]
    fn multiplicities_match_exhaustive_signs() {
        for n in 2..=9 {
            for first in [1. / n as f64, 0.5] {
                let mut u = vec![((1. - first) / (2. * (n - 1) as f64)).sqrt(); n];
                u[0] = (first / 2.).sqrt();
                let (mut gap, mut proxy) = (0., 0.);
                for mask in 0..(1 << n) {
                    let v: Vec<_> = u
                        .iter()
                        .enumerate()
                        .map(|(i, &x)| if mask & (1 << i) == 0 { x } else { -x })
                        .collect();
                    let r = Reading::measure(&u, &v);
                    gap += r.total - r.minimum();
                    proxy += survival(r.minimum());
                }
                let e = ensemble(n, first);
                close(e.error, gap / (1 << n) as f64);
                close(e.proxy, proxy / (1 << n) as f64);
            }
        }
    }
    #[test]
    fn concentration_and_obstruction() {
        for n in [2, 15, 256, 16384] {
            let a = ensemble(n, 1. / n as f64);
            close(a.mean_square, 1. / n as f64);
            assert!(a.error >= 1. - 1. / (n as f64).sqrt() - 1e-12);
            let b = ensemble(n, 0.5);
            close(b.mean_square, 0.25 + 0.25 / (n - 1) as f64);
            close(b.error, 0.5);
            close(a.delayed_error, 0.);
            close(b.delayed_error, 0.);
        }
    }
    #[test]
    fn identical_present_distinct_histories() {
        let origin = Reading::measure(&[0., 0.], &[0., 0.]);
        let other = crossing(0.);
        close(origin.x, other.x);
        close(origin.y, other.y);
        close(other.recover(crossing(0.2).y, 0.2), 2.);
        close(origin.recover(0., 0.2), 0.);
        close(survival(origin.total) / survival(other.total), 49.);
    }
    #[test]
    fn corner_in_the_extremum() {
        for t in [-1., -0.01, 0., 0.01, 1.] {
            let r = crossing(t);
            close(r.minimum(), t.abs() * (t * t + 4.).sqrt());
            close(r.total, 2. + t * t);
            for lag in [-0.5, 0.01, 0.25] {
                close(r.recover(crossing(t + lag).y, lag), r.total);
            }
        }
    }
    #[test]
    fn two_and_three_scalar_samples() {
        for lag in [0.01, 0.05, 0.25, 1., 3., 10.] {
            let (a, b) = two_states(lag, 0.);
            let (c, d) = two_states(lag, lag);
            let (e, f) = two_states(lag, 2. * lag);
            close(a.x, b.x);
            close(c.x, d.x);
            close(e.x - f.x, 2. * lag * lag);
            close(a.total - b.total, 2.);
            close(from_trace(lag, [a.x, c.x, e.x]), a.total);
            close(from_trace(lag, [b.x, d.x, f.x]), b.total);
        }
    }
    #[test]
    fn held_out_survival_and_future_contrast() {
        // Use the channel ratio alone. An unknown common factor can
        // change between preparations and cancels within each contrast.
        for h in [0.02, 0.25, 1.] {
            let x = [0., h, 2. * h, 3. * h].map(|s: f64| {
                let u = [1. + s, 2. - 0.5 * s];
                let v = [1., -0.5];
                let nuisance = (-0.1 * (1. + s)).exp();
                let a = nuisance * survival(u[0] * u[0] + u[1] * u[1]);
                let b = nuisance * survival(v[0] * v[0] + v[1] * v[1]);
                (b.ln() - a.ln()) / (1. + H).ln()
            });
            let q = from_trace(h, [x[0], x[1], x[2]]);
            close(q, 6.25);
            close(survival(q), survival(6.25));
            close(x[3], 3. * x[2] - 3. * x[1] + x[0]);
            let mut worst = 0f64;
            for mask in 0usize..16 {
                let y: [f64; 4] = std::array::from_fn(|j| {
                    x[j] + if mask & (1usize << j) == 0 { EPS } else { -EPS }
                });
                worst = worst.max((y[3] - 3. * y[2] + 3. * y[1] - y[0]).abs());
            }
            close(worst, 8. * EPS);
        }
    }
    #[test]
    fn sharp_noise_bound() {
        for lag in [0.01, 0.05, 0.25, 1.] {
            close(worst_error(lag), EPS * (1. + 2. / lag));
            close(trace_noise(lag), EPS * (1. + 4. / lag.powi(2)));
        }
    }
}
