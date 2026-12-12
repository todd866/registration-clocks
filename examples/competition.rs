//! Constant microscopic rates only. A pair meeting silences one member.
//! Generate trajectories from exponential races, never from the target law.
use std::fmt::Write;

const A: f64 = 0.76;
const SEED: u64 = 0x3a58_5071_93af_2451;

struct Rng(u64);
impl Rng {
    fn bits(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn open(&mut self) -> f64 {
        ((self.bits() >> 12) as f64 + 0.5) / ((1u64 << 52) as f64)
    }
    fn pick(&mut self, n: usize) -> usize {
        assert!(n > 0);
        let n = n as u64;
        let cutoff = n.wrapping_neg() % n;
        loop {
            let v = (self.bits() as u128) * n as u128;
            if v as u64 >= cutoff {
                return (v >> 64) as usize;
            }
        }
    }
}
#[derive(Clone, Copy)]
struct Design {
    n: usize,
    a: f64,
    a_wins: bool,
}
#[derive(Clone)]
struct Assembly {
    // Smaller rank wins. A means all ranks up to the selected threshold.
    live: Vec<usize>,
    threshold: usize,
    count_a: usize,
}
impl Assembly {
    fn new(n: usize, k: usize) -> Self {
        assert!(k <= n && n > 0);
        let mut live = vec![1; n];
        live[..k].fill(0);
        Self {
            live,
            count_a: k,
            threshold: 0,
        }
    }
    // A uniformly sampled ordered pair. Ties silence the second.
    fn compete(&mut self, wins: bool, rng: &mut Rng) {
        let i = rng.pick(self.live.len());
        let j0 = rng.pick(self.live.len() - 1);
        let j = j0 + usize::from(j0 >= i);
        let loser = if self.live[i] != self.live[j] && (self.live[j] < self.live[i]) == wins {
            i
        } else {
            j
        };
        self.count_a -= usize::from(self.live.swap_remove(loser) <= self.threshold);
    }
    // Return a waiting time if a report occurs by the specified horizon.
    // Otherwise preserve the surviving assembly, so a later intervention
    // acts on that very state. The unspent exponential race is memoryless.
    fn run(&mut self, d: Design, only_a: bool, horizon: f64, rng: &mut Rng) -> Option<f64> {
        let mut t = 0.;
        loop {
            let m = self.live.len();
            let r = if only_a { self.count_a } else { m };
            let pair = (m * (m - 1)) as f64;
            let alarm = d.a * r as f64;
            let total = pair + alarm;
            if total == 0. {
                return None;
            }
            t -= rng.open().ln() * d.n as f64 / total;
            if t > horizon {
                return None;
            }
            if rng.open() * total < alarm {
                return Some(t);
            }
            self.compete(d.a_wins, rng);
        }
    }
}

// Exact finite-population first-step recurrences. N fixes the time unit.
// The Laplace transform at s=1 exists even on the infinite-mean branch.
fn moments(n: usize, k: usize, a: f64) -> (f64, f64, f64) {
    assert!(k > 0 && k <= n && a > 0.);
    let (mut mean, mut transform, mut reach) = (0., 0., 1.);
    for m in 1..=k {
        let rate = (m * (m - 1)) as f64 / n as f64;
        let alarm = m as f64 * a / n as f64;
        mean = (1. + rate * mean) / (rate + alarm);
        transform = (alarm + rate * transform) / (1. + rate + alarm);
        if m > 1 {
            reach *= rate / (rate + alarm);
        }
    }
    (mean, transform, reach)
}

fn tail(a: f64, t: f64) -> f64 {
    (-a * t.ln_1p()).exp()
}

fn sample(d: Design, k: usize, only_a: bool, trials: usize, seed: u64) -> Vec<f64> {
    let mut rng = Rng(seed);
    let mut waits: Vec<_> = (0..trials)
        .map(|_| {
            Assembly::new(d.n, k)
                .run(d, only_a, f64::INFINITY, &mut rng)
                .unwrap_or(f64::INFINITY)
        })
        .collect();
    waits.sort_unstable_by(f64::total_cmp);
    waits
}
fn survive(sorted: &[f64], t: f64) -> f64 {
    1. - sorted.partition_point(|x| *x <= t) as f64 / sorted.len() as f64
}
fn laplace(xs: &[f64]) -> f64 {
    xs.iter().map(|x| (-x).exp()).sum::<f64>() / xs.len() as f64
}

struct Switch {
    pre: usize,
    post: usize,
    total: usize,
    sum_a: f64,
    sum_sq: f64,
}
impl Switch {
    fn prob(&self) -> f64 {
        self.post as f64 / self.pre as f64
    }
    fn active_a(&self) -> f64 {
        self.sum_a / self.pre as f64
    }
    fn rms(&self) -> f64 {
        (self.sum_sq / self.pre as f64).sqrt()
    }
}
fn switched(
    d: Design,
    k: usize,
    t: f64,
    u: f64,
    selected: bool,
    trials: usize,
    seed: u64,
) -> Switch {
    let mut s = Switch {
        pre: 0,
        post: 0,
        total: trials,
        sum_a: 0.,
        sum_sq: 0.,
    };
    // Separate random streams keep the exact same competition histories
    // until the intervention, including across different preparations.
    let (mut before, mut after) = (Rng(seed), Rng(seed ^ 0xbdbd_20ce_83bf_5e8a));
    for _ in 0..trials {
        let mut x = Assembly::new(d.n, k);
        if x.run(d, false, t, &mut before).is_some() {
            continue;
        }
        s.pre += 1;
        s.sum_a += x.count_a as f64 / d.n as f64;
        s.sum_sq += (x.live.len() as f64 / d.n as f64 - 1. / (1. + t)).powi(2);
        if x.run(d, selected, u, &mut after).is_none() {
            s.post += 1;
        }
    }
    s
}

fn main() {
    let csv = std::env::args().any(|s| s == "--csv");
    const TRIALS: usize = 40000;
    let mut table = String::new();
    writeln!(
        table,
        "Synthetic competition. {TRIALS} fresh preparations per condition. a={A}."
    )
    .unwrap();
    writeln!(table,"  N    S(1)    S(4)   S(16)   S(64)    E[wait]  exact_mean  E[exp(-T)]   exact     reach_last").unwrap();
    if csv {
        println!("n,time,observed,limit");
    }
    for n in [8, 32, 128, 512] {
        let d = Design {
            n,
            a: A,
            a_wins: true,
        };
        let waits = sample(d, n / 4, false, TRIALS, SEED + n as u64);
        let (mean, l, reach) = moments(n, n, A);
        let avg = waits.iter().sum::<f64>() / TRIALS as f64;
        write!(table, "{n:3}").unwrap();
        for t in [1., 4., 16., 64.] {
            write!(table, "   {:.4}", survive(&waits, t)).unwrap();
        }
        writeln!(
            table,
            "   {avg:8.3}  {mean:10.3}  {:10.5}  {l:8.5}  {reach:10.5}",
            laplace(&waits)
        )
        .unwrap();
        if csv {
            for j in 0..=80 {
                let t = 2f64.powf(j as f64 / 10.) - 1.;
                println!("{n},{t:.10},{:.8},{:.10}", survive(&waits, t), tail(A, t));
            }
        }
    }
    if csv {
        return;
    }
    write!(table, "lim").unwrap();
    for t in [1., 4., 16., 64.] {
        write!(table, "   {:.4}", tail(A, t)).unwrap();
    }
    writeln!(table, "   infinite").unwrap();
    writeln!(
        table,
        "No pair interactions, all report. Exact exponential S(4) = {:.5}",
        (-4. * A).exp()
    )
    .unwrap();
    writeln!(
        table,
        "\nAt a=1 the exact mean is harmonic. At a>1 the limiting mean is 1/(a-1)."
    )
    .unwrap();
    writeln!(table, "  N         a=.76      a=1.00     a=1.59").unwrap();
    for n in [8, 32, 128, 512, 2048, 8192] {
        writeln!(
            table,
            "{n:4}   {:10.4}  {:10.4}  {:10.4}",
            moments(n, n, A).0,
            moments(n, n, 1.).0,
            moments(n, n, 1.59).0
        )
        .unwrap();
    }
    let (t, u) = (3., 4.);
    writeln!(
        table,
        "\nAt t={t}, switch survivors to an A-only or unchanged reporter for u={u} more units."
    )
    .unwrap();
    writeln!(
        table,
        "N   fraction  gate    survivors   RMS(x)    active_A/N    no_report   limit    MC_se"
    )
    .unwrap();
    for n in [32, 128, 512] {
        let d = Design {
            n,
            a: A,
            a_wins: true,
        };
        for k in [n / 4, 3 * n / 4] {
            for select in [false, true] {
                let s = switched(d, k, t, u, select, TRIALS, SEED + 77 + n as u64);
                let f = k as f64 / n as f64;
                let g = if select { f } else { 1. };
                let pred = tail(A, u * g / (1. + g * t));
                let gate = if select { "A" } else { "all" };
                let se = (s.prob() * (1. - s.prob()) / s.pre as f64).sqrt();
                writeln!(table,"{n:3}   {f:.2}      {gate:3}  {:5}/{:5}   {:.5}    {:.5}       {:.5}    {pred:.5}  {se:.5}",s.pre,s.total,s.rms(),s.active_a(),s.prob()).unwrap();
            }
        }
    }
    let d = Design {
        n: 512,
        a: A,
        a_wins: false,
    };
    let rev = switched(d, 128, t, u, true, TRIALS, SEED + 77 + 512);
    writeln!(
        table,
        "Reversed competition, A loses mixed pairs. N=512, fraction=.25, A-only no_report={:.5}",
        rev.prob()
    )
    .unwrap();
    let trials = 24000;
    writeln!(
        table,
        "\nSix ranks, N=144. Separate cohorts of {trials} starts per pattern and threshold."
    )
    .unwrap();
    writeln!(
        table,
        "After one quiet unit, test for three more quiet units. Bits printed high to low."
    )
    .unwrap();
    for sel in [true, false] {
        let mut good = 0;
        if sel {
            writeln!(table, "pattern   cut_1    cut_3    cut_5   inferred").unwrap();
        }
        for (b, (p, c)) in codes(16, trials, sel, SEED + 34).into_iter().enumerate() {
            if sel {
                writeln!(
                    table,
                    "    {b:03b}  {:.5}  {:.5}  {:.5}      {c:03b}",
                    p[0], p[1], p[2]
                )
                .unwrap();
            }
            good += usize::from(b == c);
        }
        writeln!(table, "Correct cohort patterns, selective={sel}: {good}/8").unwrap();
    }
    writeln!(
        table,
        "\nIndependent repeats. Full pattern correct out of 8 patterns x 10 runs."
    )
    .unwrap();
    for starts in [500usize, 4000, 24000] {
        let mut scores = [0; 4];
        for run in 0..10 {
            let seed = SEED + 10000 + 100 * starts as u64 + run;
            for (truth, (_, guess)) in codes(16, starts, true, seed).into_iter().enumerate() {
                scores[3] += usize::from(truth == guess);
                for (j, s) in scores[..3].iter_mut().enumerate() {
                    *s += usize::from((truth ^ guess) & (1 << j) == 0);
                }
            }
        }
        writeln!(
            table,
            "{starts:5} starts per threshold and pattern. Per bit {}/80 {}/80 {}/80, full {}/80",
            scores[0], scores[1], scores[2], scores[3]
        )
        .unwrap();
    }
    print!("{table}");
}

// Each consecutive pair has the same total. A bit transfers units
// between strong and weak members of the pair. Probe the odd prefix.
fn ranked(bits: usize, cut: usize, scale: usize) -> Assembly {
    assert!(bits < 8 && cut < 3 && scale > 0);
    let mut live = Vec::with_capacity(9 * scale);
    for pair in 0..3 {
        let high = 1 + ((bits >> pair) & 1);
        live.extend(std::iter::repeat_n(2 * pair, scale * high));
        live.extend(std::iter::repeat_n(2 * pair + 1, scale * (3 - high)));
    }
    let count_a = live.iter().filter(|&&x| x <= 2 * cut).count();
    Assembly {
        live,
        count_a,
        threshold: 2 * cut,
    }
}

fn codes(scale: usize, trials: usize, selected: bool, seed: u64) -> Vec<([f64; 3], usize)> {
    let d = Design {
        n: scale * 9,
        a: A,
        a_wins: true,
    };
    let mut out = Vec::new();
    let mut rng = Rng(seed);
    // Probe on fresh preparations after one common unit, then observe
    // for three more units. Classification thresholds are fixed before
    // simulation and are not learned from these trials.
    let pred = |f: f64| tail(A, 3. * f / (1. + f));
    for bits in 0..8 {
        let mut decoded = 0;
        let mut probs = [0.; 3];
        for (cut, result) in probs.iter_mut().enumerate() {
            let (mut pre, mut post) = (0, 0);
            let base = ranked(bits, cut, scale);
            for _ in 0..trials {
                let mut state = base.clone();
                if state.run(d, false, 1., &mut rng).is_none() {
                    pre += 1;
                    post += usize::from(state.run(d, selected, 3., &mut rng).is_none());
                }
            }
            assert!(pre > 0);
            *result = post as f64 / pre as f64;
            let f = (3 * cut + 1) as f64 / 9.;
            let midpoint = (pred(f) + pred(f + 1. / 9.)) / 2.;
            if *result < midpoint {
                decoded |= 1 << cut;
            }
        }
        out.push((probs, decoded));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn common_record_exactly_independent_of_ranks_and_winner() {
        let d = Design {
            n: 45,
            a: A,
            a_wins: true,
        };
        for i in 0..500 {
            let mut rng = Rng(SEED + i);
            let mut control = Rng(SEED + i);
            let t = ranked(0, 0, 5).run(d, false, f64::INFINITY, &mut rng);
            let u = ranked(7, 2, 5).run(
                Design { a_wins: false, ..d },
                false,
                f64::INFINITY,
                &mut control,
            );
            assert_eq!(t, u);
        }
    }
    #[test]
    fn finite_identities() {
        for n in [1, 2, 8, 32, 512] {
            let h: f64 = (1..=n).map(|j| 1. / j as f64).sum();
            assert!((moments(n, n, 1.).0 - h).abs() < 1e-10);
            for a in [0.76, 1.59, 2.] {
                let (m, _, p) = moments(n, n, a);
                assert!(((a - 1.) * m - 1. + n as f64 * p / a).abs() < 1e-9);
                assert!(m <= n as f64 / a);
            }
        }
    }
    #[test]
    fn exact_transform_for_selected_and_pooled() {
        for (n, k, gate) in [(1, 1, true), (32, 8, true), (32, 8, false), (64, 0, false)] {
            let d = Design {
                n,
                a: A,
                a_wins: true,
            };
            let waits = sample(d, k, gate, 15000, SEED);
            assert!((laplace(&waits) - moments(n, if gate { k } else { n }, A).1).abs() < 0.012);
        }
    }
    #[test]
    fn selective_detector_can_fall_silent() {
        let d = Design {
            n: 24,
            a: A,
            a_wins: true,
        };
        assert_eq!(
            Assembly::new(24, 0).run(d, true, f64::INFINITY, &mut Rng(SEED)),
            None
        );
        assert!(Assembly::new(24, 1)
            .run(d, true, f64::INFINITY, &mut Rng(SEED))
            .is_some());
    }
    #[test]
    fn no_switch_keeps_the_same_paths() {
        let d = Design {
            n: 64,
            a: A,
            a_wins: true,
        };
        let x = switched(d, 16, 3., 4., false, 5000, SEED);
        let y = switched(d, 48, 3., 4., false, 5000, SEED);
        assert_eq!((x.pre, x.post), (y.pre, y.post));
        assert!(x.active_a() < y.active_a());
    }
    #[test]
    fn one_bit_affects_only_its_own_threshold() {
        for b in 0..8 {
            for cut in 0..3 {
                let v = ranked(b, cut, 4);
                assert_eq!(v.count_a, 4 * (3 * cut + 1 + ((b >> cut) & 1)));
                assert_eq!(v.live.len(), 36);
            }
        }
    }
}
