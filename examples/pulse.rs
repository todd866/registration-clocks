//! Run with cargo run --offline --release --example pulse.
//! Figure 9 uses integer hundredths. Everything else is a synthetic experiment.
use std::f64::consts::{PI, TAU};

const DATA: &str = include_str!("../figure9.csv");
const TIMES: [f64; 4] = [1.0 / 256.0, 1.0 / 16.0, 1.0, 16.0];
const V: [f64; 4] = [-1.0, 18.0, -33.0, 16.0];
const BASE: f64 = 0.76;
const LAG: f64 = 0.5;
const SEED: u64 = 20261212;

struct Rng(u64);
impl Rng {
    // SplitMix64. Midpoints of 2^52 cells avoid the endpoints.
    fn uniform(&mut self) -> f64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
        (((x ^ (x >> 31)) >> 12) as f64 + 0.5) / (1u64 << 52) as f64
    }
}

// A,C = post minus during. B,D = pre minus during, heart first.
// Test a separate common affine coordinate per subject, using the sharp
// minimum absolute component error, including errors on all six values.
fn figures() -> Vec<(usize, i64, i64, i64, i64)> {
    DATA.lines()
        .skip(1)
        .map(|s| {
            let mut fields = s.split(',');
            let id = fields.next().unwrap().parse().unwrap();
            let [h, e, i, f, j, g]: [i64; 6] = fields
                .map(|x| {
                    let v = x.strip_prefix("0.").unwrap();
                    assert_eq!(v.len(), 2);
                    v.parse().unwrap()
                })
                .collect::<Vec<_>>()
                .try_into()
                .unwrap();
            let (a, b, c, d) = (j - i, h - i, g - f, e - f);
            assert!(a > 0 && c > 0 && (0..=a).contains(&b) && (0..=c).contains(&d));
            (id, a, b, c, d)
        })
        .collect()
}
fn affine_test() {
    println!("Figure 9. Each row gets its own fraction. Changes in hundredths, errors in delta.");
    println!("id   A  B  C  D  fraction  minimum_error  fits_0.005");
    let mut worst: f64 = 0.;
    let mut count = [0; 4];
    for (id, a, b, c, d) in figures() {
        let gap = (c * b - a * d).abs();
        let err = gap as f64 / (200. * (a + c) as f64);
        let u = (b + d) as f64 / (a + c) as f64;
        println!(
            "{id:2}  {a:2} {b:2} {c:2} {d:2}   {u:.5}      {err:.6}       {}",
            gap <= a + c
        );
        worst = worst.max(err);
        for (i, n) in [1, 2, 3, 4].iter().enumerate() {
            count[i] += usize::from(gap > n * (a + c));
        }
    }
    println!(
        "incompatible at errors 0.005, 0.010, 0.015, 0.020 = {count:?}, all fit by {worst:.7}"
    );
}

// A k-ball has radial CDF q^k. Given Q, each trial wins with
// probability Q^m. Opportunities occur as a unit-rate Poisson process.
// Compare multiple k at fixed k/m, then fixed m.
fn shells() {
    println!("\nSynthetic. Radius concentrates. Alignment depth sets sensitivity.");
    println!("k    m    mean_Q    mean_Q_pow_m   P(wait>10)  P(wait>100)  local_tail_slope");
    for (k, m) in [(3, 4), (30, 40), (300, 400), (300, 40)] {
        let mut r = Rng(SEED);
        let mut v = [0.0_f64; 4];
        const N: usize = 250_000;
        for _ in 0..N {
            let u = r.uniform();
            let q = u.powf(1. / k as f64);
            let rate = q.powi(m);
            let t = -r.uniform().ln() / rate;
            v[0] += q;
            v[1] += rate;
            v[2] += f64::from(t > 10.);
            v[3] += f64::from(t > 100.);
        }
        let [q, l, s, t] = v.map(|x| x / N as f64);
        println!(
            "{k:3}  {m:3}   {q:.6}     {l:.6}       {s:.6}     {t:.6}        {}",
            if t > 0. {
                format!("{:.4}", (s / t).log10())
            } else {
                "unresolved".into()
            }
        );
    }
}

// First registration wins. Each available channel has a Lomax survivor.
// BASE and private mass are chosen to illustrate subject 8 on the lower branch.
// The reset redraws the sign independently of the initial preparation. No weights are fitted.
#[derive(Clone, Copy)]
struct Model {
    w: [f64; 4],
}
impl Model {
    fn new(private: f64, sign: f64) -> Self {
        assert!(private >= 0. && (-1.0..=1.0).contains(&sign));
        Self {
            w: V.map(|v| private * (v.abs() + 0.9 * sign * v) / 68.),
        }
    }
    fn hazard(&self, t: f64) -> f64 {
        BASE / (1. + t)
            + self
                .w
                .iter()
                .zip(TIMES)
                .map(|(w, a)| w / (t + a))
                .sum::<f64>()
    }
    fn survival(&self, t: f64) -> f64 {
        let cost = BASE * t.ln_1p()
            + self
                .w
                .iter()
                .zip(TIMES)
                .map(|(w, a)| w * (t / a).ln_1p())
                .sum::<f64>();
        (-cost).exp()
    }
    fn draw(&self, r: &mut Rng) -> f64 {
        let mut first = (-r.uniform().ln() / BASE).exp_m1();
        for (&w, a) in self.w.iter().zip(TIMES) {
            // Skip large exponentials once they cannot win the race.
            if w > 0. {
                let log = -r.uniform().ln() / w;
                if log < (first / a).ln_1p() {
                    first = log.exp_m1() * a;
                }
            }
        }
        first
    }
}
// A reversible two-cycle in registration count. A random reset draws a
// fresh orientation on every trial and has exactly the same pooled law.
fn orient(start: bool, ticks: usize) -> bool {
    start ^ (ticks % 2 == 1)
}
fn trial(r: &mut Rng, n: usize, memory: bool) -> f64 {
    let arms = [Model::new(0.10, -1.), Model::new(0.10, 1.)];
    let mut score = 0_i64;
    for i in 0..n {
        let ticks = 8 + i % 2;
        let mut draw = |start| {
            let state = if memory {
                orient(start, ticks)
            } else {
                r.uniform() < 0.5
            };
            i64::from(arms[usize::from(state)].draw(r) > LAG)
        };
        let diff = draw(false) - draw(true);
        score += if ticks % 2 == 0 { diff } else { -diff };
    }
    score as f64 / n as f64
}
fn release() {
    println!("\nSynthetic. Independently restarted lag distributions. S is P(wait>0.5).");
    println!("stage   alpha     S_plus     S_minus     S_redraw   even_diff   odd_diff");
    for (stage, b) in [("pre", 0.07), ("locked", 0.), ("post", 0.10)] {
        let [p, m] = [1., -1.].map(|s| Model::new(b, s).survival(LAG));
        println!(
            "{stage:6}   {:.2}     {p:.6}   {m:.6}    {:.6}   {:+.6}   {:+.6}",
            BASE + b,
            (m + p) / 2.,
            m - p,
            p - m
        );
    }
    let (p, m) = (Model::new(0.1, 1.), Model::new(0.1, -1.));
    for t in [0., 0.5, 17. / 16., 2.] {
        println!(
            "release lag {t:.4} hazard plus-minus {:+.8}",
            p.hazard(t) - m.hazard(t)
        );
    }
    println!("500 repetitions. Evenly split over 8 and 9 ticks. Parity-adjusted survival contrast. Empirical central 95% across runs.");
    let mut r = Rng(SEED + 1);
    for n in [250, 1000, 4000] {
        for memory in [true, false] {
            let mut sims: Vec<_> = (0..500).map(|_| trial(&mut r, n, memory)).collect();
            sims.sort_by(f64::total_cmp);
            println!(
                "n per arm {n:4} retain {memory:5} mean {:+.5} interval [{:+.5}, {:+.5}]",
                sims.iter().sum::<f64>() / 500.,
                sims[12],
                sims[487]
            );
        }
    }
}

// The same locked waiting law with a different ordering of its quantiles.
// A random rotation with refresh yields a known damped autocorrelation
// for the bounded score cos(pi * S(T)), even when E[T] diverges.
fn ordering(p: f64) -> (f64, Vec<f64>) {
    let mut rng = Rng(SEED + 2);
    let mut theta = rng.uniform() * TAU;
    let model = Model::new(0., 0.);
    let mut over = 0;
    let mut x = Vec::new();
    for _ in 0..200_000 {
        theta = if rng.uniform() < p {
            (theta + PI / 4.) % TAU
        } else {
            rng.uniform() * TAU
        };
        let u = theta.min(TAU - theta) / PI;
        let wait = (-u.ln() / BASE).exp_m1();
        over += usize::from(wait > LAG);
        x.push((PI * model.survival(wait)).cos());
    }
    let avg = x.iter().sum::<f64>() / x.len() as f64;
    let ss = x.iter().map(|v| (v - avg).powi(2)).sum::<f64>();
    let acf = [1, 2, 4, 8, 12, 16].map(|k| {
        x.iter()
            .zip(&x[k..])
            .map(|(a, b)| (a - avg) * (b - avg))
            .sum::<f64>()
            / ss
    });
    (over as f64 / x.len() as f64, acf.to_vec())
}
// Two ways of choosing origins on exactly the same binned event train.
// Events take at least one bin. Window (s, s+l] excludes any anchor event.
// This is the event-count stage, with no EEG acquisition or stripe filter.
const WIDTHS: [usize; 6] = [16, 32, 64, 128, 256, 512];
fn train(r: &mut Rng, bins: usize, alpha: Option<f64>) -> Vec<u32> {
    let mut counts = vec![0; bins + 1];
    let mut i = 0;
    loop {
        let e = -r.uniform().ln();
        let wait = match alpha {
            Some(a) => (e / a).exp_m1(),
            None => e / (-0.9_f64.ln()),
        };
        if wait > (bins - i) as f64 {
            break;
        }
        i += (wait.ceil() as usize).max(1);
        counts[i] = 1;
    }
    for i in 1..=bins {
        counts[i] += counts[i - 1];
    }
    counts
}
fn entropy(hist: &[usize]) -> f64 {
    let n: usize = hist.iter().sum();
    assert!(n > 0);
    hist.iter()
        .filter(|&&x| x > 0)
        .map(|&x| {
            let p = x as f64 / n as f64;
            -p * p.ln()
        })
        .sum()
}
fn clocks(c: &[u32]) -> [f64; 4] {
    let mut cov = [0.; 2];
    let mut empty = 0.;
    for (i, l) in WIDTHS.into_iter().enumerate() {
        let mut h = [vec![0; l + 1], vec![0; l + 1]];
        for s in 0..c.len() - l {
            let k = (c[s + l] - c[s]) as usize;
            h[0][k] += 1;
            // Time zero is a known renewal in this simulation.
            if s == 0 || c[s] > c[s - 1] {
                h[1][k] += 1;
            }
        }
        let starts = c.len() - l;
        assert!(starts - h[0][0] <= l * (*c.last().unwrap() as usize));
        if l == 64 {
            empty = h[0][0] as f64 / starts as f64;
        }
        for j in 0..2 {
            cov[j] += (i as f64 - 2.5) * entropy(&h[j]);
        }
    }
    let denom = 17.5 * 2.0_f64.ln();
    [
        *c.last().unwrap() as f64,
        empty,
        cov[0] / denom,
        cov[1] / denom,
    ]
}
fn origins() {
    const RUNS: usize = 64;
    println!(
        "\nSynthetic. Median per column over {RUNS} trains. Nested prefixes. Widths {WIDTHS:?}."
    );
    println!("law          bins   events   empty64  uniform_start_slope  event_start_slope  event_start_IQR");
    for (law, a) in [("Lomax0.76", Some(BASE)), ("geometric", None)] {
        let mut r = Rng(SEED + 3);
        let lens = [1 << 14, 1 << 17, 1 << 20];
        let mut rows = [vec![], vec![], vec![]];
        for _ in 0..RUNS {
            let c = train(&mut r, lens[2], a);
            for (j, n) in lens.iter().enumerate() {
                rows[j].push(clocks(&c[..=*n]));
            }
        }
        for (n, row) in lens.into_iter().zip(rows) {
            let cols = [0, 1, 2, 3].map(|j| {
                let mut v: Vec<_> = row.iter().map(|x| x[j]).collect();
                v.sort_by(f64::total_cmp);
                [16, 32, 48].map(|i| (v[i - 1] + v[i]) * 0.5)
            });
            let [m, e, u, x] = cols.map(|c| c[1]);
            println!("{law} {n:7} {m:8.1}   {e:.4}        {u:.4}              {x:.4}         [{:.4},{:.4}]",cols[3][0],cols[3][2]);
        }
    }
}

fn main() {
    affine_test();
    shells();
    release();
    origins();
    println!("\nSynthetic locked waits. Bounded-score ACF at lags 1,2,4,8,12,16.");
    for p in [0., 0.9] {
        let (s, a) = ordering(p);
        println!("p={p:.1}  S(0.5)={s:.6}  ACF {a:.4?}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn near(x: f64, y: f64) {
        assert!((x - y).abs() < 1e-10, "{x} vs {y}");
    }
    #[test]
    fn origins_for_unit_and_single_event_trains() {
        let c: Vec<_> = (0..2049u32).collect();
        assert_eq!(clocks(&c), [2048., 0., 0., 0.]);
        let single: Vec<_> = (0..2049u32).map(|i| u32::from(i >= 1000)).collect();
        let m = clocks(&single);
        near(m[1], 1. - 64. / 1985.);
        near(m[3], 0.);
        near(entropy(&[42, 42]), 2.0_f64.ln());
    }
    #[test]
    fn rounding_bound_is_sharp_on_all_rows() {
        let rows = figures();
        assert_eq!(rows.len(), 9);
        let mut ids = vec![];
        for (id, a, b, c, d) in rows {
            if (c * b - a * d).abs() > a + c {
                ids.push(id);
            }
            let u = (b + d) as f64 / (a + c) as f64;
            let e = (c * b - a * d) as f64 / (2. * (a + c) as f64);
            near(b as f64 - e, e + u * a as f64);
            near(d as f64 + e, -e + u * c as f64);
        }
        assert_eq!(ids, [1, 3, 6, 7]);
    }
    #[test]
    fn pathwise_scaling() {
        let mut r = Rng(SEED);
        for _ in 0..1000 {
            let u = r.uniform();
            near(u.powf(1. / 3.).powi(4), u.powf(1. / 300.).powi(400));
        }
    }
    #[test]
    fn blind_under_lock_and_matched_at_release_endpoints() {
        let mut a = Rng(SEED);
        let mut b = Rng(SEED);
        for _ in 0..1000 {
            assert_eq!(
                Model::new(0., 1.).draw(&mut a),
                Model::new(0., -1.).draw(&mut b)
            );
        }
        let (p, m) = (Model::new(0.1, 1.), Model::new(0.1, -1.));
        for x in [p, m] {
            near(x.w.iter().sum(), 0.1);
            near(x.survival(0.), 1.);
            assert!(x.w.iter().all(|&w| w > 0.));
        }
        let logpref = |x: Model| x.w.iter().zip(TIMES).map(|(w, t)| w * t.ln()).sum::<f64>();
        near(logpref(p), logpref(m));
        near(p.hazard(0.), m.hazard(0.));
        near(p.hazard(17. / 16.), m.hazard(17. / 16.));
        assert!(p.hazard(0.5) > m.hazard(0.5) && p.hazard(2.) < m.hazard(2.));
        assert!(m.survival(LAG) - p.survival(LAG) > 0.038);
    }
    #[test]
    fn release_carries_history_only_with_memory() {
        for k in 0..100 {
            assert_ne!(orient(true, k), orient(false, k));
            assert_eq!(orient(true, k), orient(false, k + 1));
        }
        let mut r = Rng(SEED + 7);
        assert!((trial(&mut r, 100_000, true) - 0.03893).abs() < 0.01);
        assert!(trial(&mut r, 100_000, false).abs() < 0.01);
    }
    #[test]
    fn damped_order_preserves_one_wait_law() {
        for p in [0., 0.9] {
            let (s, acf) = ordering(p);
            assert!((s - Model::new(0., 0.).survival(LAG)).abs() < 0.005);
            for (obs, k) in acf.iter().zip([1, 2, 4, 8, 12, 16]) {
                assert!((obs - p.powi(k) * (PI * k as f64 / 4.).cos()).abs() < 0.015);
            }
        }
    }
}
