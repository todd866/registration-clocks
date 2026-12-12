//! Autonomous competition with reversible local inhibition.
//! This is the exact count projection of the pair process. No report
//! changes the active count, except in the labelled reset control.
use std::fmt::Write;

const A: f64 = 0.76;
const SEED: u64 = 0x965f_3dad_5e70_5c72;
struct Rng(u64);
impl Rng {
    fn open(&mut self) -> f64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^= z >> 31;
        ((z >> 12) as f64 + 0.5) / ((1u64 << 52) as f64)
    }
}

#[derive(Clone, Copy, Debug)]
enum Mechanism {
    Reset,
    Background(f64),
    Local { expire: f64, contact: f64 },
}
fn fast(l: f64) -> Mechanism {
    Mechanism::Local {
        expire: l,
        contact: l * l,
    }
}

#[derive(Clone, Copy)]
struct Population {
    n: usize,
    live: usize,
    signals: usize,
}
impl Population {
    fn new(n: usize) -> Self {
        assert!(n > 0);
        Self {
            n,
            live: n,
            signals: 0,
        }
    }
    fn emit(&mut self, m: Mechanism) {
        match m {
            Mechanism::Reset => self.live = self.n,
            Mechanism::Local { .. } => self.signals += 1,
            Mechanism::Background(_) => (),
        }
    }
    // Exact jump simulation. Aggregate rates count each permitted local
    // interaction. A contact with an already-active unit is a null event.
    fn step(&mut self, m: Mechanism, report: bool, rng: &mut Rng) -> (f64, bool) {
        debug_assert!(self.live >= 1 && self.live <= self.n);
        let s = self.signals as f64;
        let x = self.live as f64 / self.n as f64;
        let (gain, loss) = match m {
            Mechanism::Reset => (0., 0.),
            Mechanism::Background(g) => (g, 0.),
            Mechanism::Local { expire, contact } => (contact * s, expire * s),
        };
        let competition = x * (self.live - 1) as f64;
        let wake = gain * (self.n - self.live) as f64;
        let alarm = if report { A * x } else { 0. };
        let total = alarm + competition + loss + wake;
        assert!(total > 0. && total.is_finite());
        let dt = -rng.open().ln() / total;
        let roll = rng.open() * total;
        if roll < alarm {
            self.emit(m);
            return (dt, true);
        }
        if roll < alarm + competition {
            self.live -= 1;
        } else if roll < alarm + competition + loss {
            self.signals -= 1;
        } else {
            self.live += 1;
        }
        (dt, false)
    }
    fn wait(&mut self, m: Mechanism, rng: &mut Rng) -> f64 {
        let mut elapsed = 0.;
        loop {
            let (dt, reported) = self.step(m, true, rng);
            elapsed += dt;
            if reported {
                return elapsed;
            }
        }
    }
}

// Consecutive gaps from the same trajectory, including any overlapping signals.
fn train(m: Mechanism, n: usize, trials: usize, seed: u64) -> Vec<f64> {
    let mut p = Population::new(n);
    let mut rng = Rng(seed);
    for _ in 0..1000 {
        p.wait(m, &mut rng);
    }
    (0..trials).map(|_| p.wait(m, &mut rng)).collect()
}
fn survival(w: &[f64], t: f64) -> f64 {
    w.iter().filter(|x| **x > t).count() as f64 / w.len() as f64
}

// Compare a preceding short and long interval. Keep the observable
// bounded, since the limiting raw wait has no finite first moment.
#[derive(Default)]
struct PairStats {
    n: [usize; 2],
    soon: [usize; 2],
    quiet: [usize; 2],
    hazard: [f64; 2],
}
impl PairStats {
    fn add(&mut self, x: f64, y: f64, h: f64) {
        let i = if x <= 1. {
            0
        } else if x > 4. {
            1
        } else {
            return;
        };
        self.n[i] += 1;
        self.soon[i] += usize::from(y <= 0.05);
        self.quiet[i] += usize::from(y > 4.);
        self.hazard[i] += h;
    }
    fn quiet_gap(&self) -> f64 {
        self.quiet[1] as f64 / self.n[1] as f64 - self.quiet[0] as f64 / self.n[0] as f64
    }
    fn short(&self, i: usize) -> f64 {
        self.soon[i] as f64 / self.n[i] as f64
    }
    fn rate(&self, i: usize) -> f64 {
        self.hazard[i] / self.n[i] as f64
    }
}
fn serial(w: &[f64]) -> f64 {
    let mut s = PairStats::default();
    for p in w.windows(2) {
        s.add(p[0], p[1], 0.);
    }
    s.quiet_gap()
}
fn shuffle(w: &mut [f64], seed: u64) {
    let mut rng = Rng(seed);
    for i in (1..w.len()).rev() {
        let j = (rng.open() * (i + 1) as f64) as usize;
        w.swap(i, j);
    }
}
// Every preparation begins fully active with no signal. The first report
// occurs under the exact same random numbers for every recovery rule.
fn pairs(m: Mechanism, n: usize, trials: usize) -> PairStats {
    let (mut first, mut second) = (Rng(SEED + 1), Rng(SEED + 2));
    let mut s = PairStats::default();
    for _ in 0..trials {
        let mut p = Population::new(n);
        let x = p.wait(m, &mut first);
        let h = A * p.live as f64 / n as f64;
        let y = p.wait(m, &mut second);
        s.add(x, y, h);
    }
    s
}

// One isolated signal with reporting suppressed. This checks the bound on
// recovery at expiry without conditioning on the absence of observed reports.
fn clearance(m: Mechanism, n: usize, trials: usize) -> (f64, f64) {
    let mut rng = Rng(SEED + 4);
    let (mut dt, mut fraction) = (0., 0.);
    for _ in 0..trials {
        let mut p = Population {
            n,
            live: 1,
            signals: 1,
        };
        while p.signals > 0 {
            dt += p.step(m, false, &mut rng).0;
        }
        fraction += p.live as f64 / n as f64;
    }
    (dt / trials as f64, fraction / trials as f64)
}
fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if !args.is_empty() {
        match cli(&args) {
            Ok(line) => println!("{line}"),
            Err(msg) => {
                eprintln!("{msg}");
                std::process::exit(2);
            }
        }
        return;
    }
    const M: usize = 60000;
    const N: usize = 128;
    let mut out = String::new();
    let x = 5f64.ln() / 4.;
    let base = Mechanism::Background(x * x / (1. - x));
    writeln!(
        out,
        "Synthetic. N={N}, a={A}, {M} consecutive gaps after 1000 discarded events per row."
    )
    .unwrap();
    writeln!(
        out,
        "Local L uses d=L and r=L^2. Serial = P(next>4 | last>4) - P(next>4 | last<=1)."
    )
    .unwrap();
    writeln!(
        out,
        "rule             S(1)     S(4)    S(16)    serial   shuffled    batch_se"
    )
    .unwrap();
    for (name, m) in [
        ("reset", Mechanism::Reset),
        ("background", base),
        ("local-1", fast(1.)),
        ("local-4", fast(4.)),
        ("local-16", fast(16.)),
        ("local-64", fast(64.)),
        ("local-256", fast(256.)),
    ] {
        let mut w = train(m, N, M, SEED);
        let (s1, s4, s16) = (survival(&w, 1.), survival(&w, 4.), survival(&w, 16.));
        let delta = serial(&w);
        let batches: Vec<_> = w
            .as_chunks::<{ M / 20 }>()
            .0
            .iter()
            .map(|b| serial(b))
            .collect();
        let avg = batches.iter().sum::<f64>() / 20.;
        let se = (batches.iter().map(|v| (v - avg).powi(2)).sum::<f64>() / (20. * 19.)).sqrt();
        shuffle(&mut w, SEED + 10);
        writeln!(
            out,
            "{name:12}  {s1:8.5} {s4:8.5} {s16:8.5} {delta:9.5} {:9.5}   {se:8.5}",
            serial(&w)
        )
        .unwrap();
    }
    writeln!(
        out,
        "\nPaired fresh starts, {M} per rule. Early T1<=1. Late T1>4. Soon T2<=.05."
    )
    .unwrap();
    writeln!(
        out,
        "rule         early_n late_n  rate_early rate_late  soon_early soon_late  quiet_gap"
    )
    .unwrap();
    for (name, m) in [
        ("reset", Mechanism::Reset),
        ("local-1", fast(1.)),
        ("local-4", fast(4.)),
        ("local-16", fast(16.)),
        ("local-64", fast(64.)),
        ("local-256", fast(256.)),
    ] {
        let s = pairs(m, N, M);
        writeln!(
            out,
            "{name:12} {:6}  {:6}    {:.5}    {:.5}    {:.5}    {:.5}   {:+.5}",
            s.n[0],
            s.n[1],
            s.rate(0),
            s.rate(1),
            s.short(0),
            s.short(1),
            s.quiet_gap()
        )
        .unwrap();
    }
    writeln!(
        out,
        "\nOne signal, start with one active unit, d=16. 10000 runs."
    )
    .unwrap();
    writeln!(
        out,
        "N     r        mean_life   sample_live   exact_live     lower     upper"
    )
    .unwrap();
    for n in [32, 128, 512, 2048] {
        for r in [256., 256. / n as f64] {
            let (life, live) = clearance(
                Mechanism::Local {
                    expire: 16.,
                    contact: r,
                },
                n,
                10000,
            );
            let exact = exact_clearance(n, 16., r)[0];
            let upper = (r + 16. / n as f64) / (16. + r);
            let lower = (upper - 1. / (16. + r)).max(1. / n as f64);
            writeln!(out,"{n:4}  {r:7.3}     {life:.5}        {live:.5}     {exact:.5}    {lower:.5}   {upper:.5}").unwrap();
        }
    }
    writeln!(
        out,
        "\nOrder diagnostic on separate synthetic runs, fixed thresholds."
    )
    .unwrap();
    for (name, m) in [("reset", Mechanism::Reset), ("local-4", fast(4.))] {
        let w = train(m, N, 12000, SEED + 932);
        writeln!(out, "{name} {}", analyze(&w, 1., 4.).unwrap()).unwrap();
    }
    print!("{out}");
}

// Deterministic cross-check of the one-emitter experiment. Solve the
// tridiagonal backward equation with reward live/N upon expiration.
fn exact_clearance(n: usize, d: f64, r: f64) -> Vec<f64> {
    assert!(n > 0 && d > 0. && r >= 0.);
    let mut rhs = vec![0.; n];
    let mut upper = vec![0.; n];
    for i in 0..n {
        let x = (i + 1) as f64 / n as f64;
        let death = x * i as f64;
        let birth = r * (n - 1 - i) as f64;
        let mut diag = d + death + birth;
        let mut b = d * x;
        if i > 0 {
            diag += death * upper[i - 1];
            b += death * rhs[i - 1];
        }
        upper[i] = -birth / diag;
        rhs[i] = b / diag;
    }
    for i in (0..n - 1).rev() {
        rhs[i] -= upper[i] * rhs[i + 1];
    }
    rhs
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_reset_changes_the_active_count_at_emission() {
        let mut p = Population {
            n: 20,
            live: 4,
            signals: 0,
        };
        p.emit(fast(2.));
        p.emit(fast(2.));
        assert_eq!((p.live, p.signals), (4, 2));
        let mut p = Population {
            n: 20,
            live: 4,
            signals: 0,
        };
        p.emit(Mechanism::Reset);
        assert_eq!((p.live, p.signals), (20, 0));
    }
    #[test]
    fn elementary_jump_is_local() {
        let mut p = Population::new(30);
        let mut rng = Rng(SEED);
        for _ in 0..30000 {
            let old = p;
            let (dt, hit) = p.step(fast(4.), true, &mut rng);
            assert!(dt.is_finite() && dt > 0.);
            assert!((1..=30).contains(&p.live));
            assert_eq!(
                old.live.abs_diff(p.live) + old.signals.abs_diff(p.signals),
                1
            );
            assert_eq!(p.signals > old.signals, hit);
        }
    }
    #[test]
    fn exact_equation_and_bounds_at_every_start() {
        for (n, d, r) in [
            (1, 1., 1.),
            (2, 16., 1.),
            (32, 16., 256.),
            (512, 1., 0.25),
            (200, 2., 0.),
        ] {
            let y = exact_clearance(n, d, r);
            for i in 0..n {
                let x = (i + 1) as f64 / n as f64;
                let death = x * i as f64;
                let birth = r * (n - i - 1) as f64;
                let gain = if i < n - 1 {
                    birth * (y[i + 1] - y[i])
                } else {
                    0.
                };
                let loss = if i > 0 { death * (y[i] - y[i - 1]) } else { 0. };
                assert!((gain - loss - d * (y[i] - x)).abs() < 1e-9);
                let upper = (r + d * x) / (d + r);
                assert!(y[i] <= upper + 1e-10 && y[i] >= upper - 1. / (d + r) - 1e-10);
            }
        }
    }
    #[test]
    fn first_gaps_match_and_rates_retain_memory() {
        let a = pairs(fast(1.), 48, 5000);
        let b = pairs(fast(64.), 48, 5000);
        assert_eq!(a.n, b.n);
        assert_eq!(a.hazard, b.hazard);
        assert!(a.rate(0) > a.rate(1) + 0.3);
        assert!(a.quiet_gap() > 0.07);
    }
    #[test]
    fn fixed_budget_fails_to_recruit_a_positive_fraction() {
        for n in [32, 128, 512, 2048] {
            let y = exact_clearance(n, 16., 256. / n as f64);
            assert!(y[0] <= 17. / n as f64 + 1e-10);
        }
    }
    #[test]
    fn simulation_matches_expiration_occupancy() {
        let (life, live) = clearance(fast(4.), 24, 20000);
        assert!((life - 0.25).abs() < 0.01);
        assert!((live - exact_clearance(24, 4., 16.)[0]).abs() < 0.012);
    }
}

// A narrow, offline adapter for one contiguous sequence of complete gaps.
// Shuffling whole intervals leaves the empirical survival curve unchanged.
fn parse_gaps(s: &str) -> Result<Vec<f64>, String> {
    let mut w = Vec::new();
    for (i, line) in s.lines().enumerate() {
        let line = line.trim();
        if line.starts_with('#') {
            continue;
        }
        let x = line
            .parse::<f64>()
            .ok()
            .filter(|x| x.is_finite() && *x > 0.)
            .ok_or_else(|| format!("line {}: expected a single finite positive gap", i + 1))?;
        w.push(x);
    }
    Ok(w)
}

fn analyze(w: &[f64], short: f64, long: f64) -> Result<String, String> {
    if !(0. < short && short < long && long.is_finite()) {
        return Err("require finite 0 < SHORT < LONG".into());
    }
    if w.iter().filter(|x| **x <= short).count() < 2 || w.iter().filter(|x| **x > long).count() < 2
    {
        return Err("need at least two short and two long gaps for the permutation check".into());
    }
    let counts = |gaps: &[f64]| {
        let mut n = [0usize; 2];
        let mut hits = [0usize; 2];
        for p in gaps.windows(2) {
            let i = if p[0] <= short {
                0
            } else if p[0] > long {
                1
            } else {
                continue;
            };
            n[i] += 1;
            hits[i] += usize::from(p[1] > long);
        }
        let delta = hits[1] as f64 / n[1] as f64 - hits[0] as f64 / n[0] as f64;
        (delta, n, hits)
    };
    let (obs, n, hits) = counts(w);
    let mut extreme = 0;
    let mut perm = w.to_vec();
    // Same two-sided statistic on every permutation. Include ties with
    // a small numerical tolerance. The +1 includes the original order.
    for j in 0..999 {
        perm.copy_from_slice(w);
        shuffle(
            &mut perm,
            (SEED + 333).wrapping_add((j as u64).wrapping_mul(0x66b7_27ed_91a8_143d)),
        );
        extreme += usize::from(counts(&perm).0.abs() + 1e-12 >= obs.abs());
    }
    Ok(format!("{} gaps, short <= {short}, long > {long}. Next long after short {}/{}, after long {}/{}. Difference {obs:+.5}. Two-sided permutation p={:.3} (999 shuffles).",w.len(),hits[0],n[0],hits[1],n[1],(1+extreme) as f64/1000.))
}

fn cli(args: &[String]) -> Result<String, String> {
    if args.len() != 4 || args[0] != "--gaps" {
        return Err("usage: recovery --gaps FILE SHORT LONG".into());
    }
    let data = std::fs::read_to_string(&args[1]).map_err(|e| e.to_string())?;
    let w = parse_gaps(&data)?;
    let short = args[2].parse().map_err(|_| "invalid SHORT")?;
    let long = args[3].parse().map_err(|_| "invalid LONG")?;
    analyze(&w, short, long)
}

#[cfg(test)]
mod ordering_tests {
    use super::*;
    #[test]
    fn rejects_missing_or_invalid_gaps() {
        assert!(parse_gaps("1\n\n3").is_err());
        assert!(parse_gaps("2\nNaN\n4").is_err());
        assert!(parse_gaps("-1").is_err());
        assert!(parse_gaps("0").is_err());
        assert!(parse_gaps("2,3").is_err());
        assert!(analyze(&[1., 1., 2.], 1., 3.).is_err());
        assert!(analyze(&[1., 1., 4., 4.], 3., 1.).is_err());
    }
    #[test]
    fn counts_pairs_without_wraparound() {
        let data = parse_gaps("# series\n1\n5\n1\n5\n").unwrap();
        let s = analyze(&data, 1., 4.).unwrap();
        assert!(s.contains("after short 2/2, after long 0/1"));
        assert!(s.contains("Difference -1.00000"));
    }
    #[test]
    fn shuffle_preserves_all_waits() {
        let mut w = train(fast(4.), 16, 1000, SEED);
        let mut copy = w.clone();
        shuffle(&mut copy, SEED + 90);
        assert_ne!(copy, w);
        w.sort_by(f64::total_cmp);
        copy.sort_by(f64::total_cmp);
        assert_eq!(w, copy);
    }
}
