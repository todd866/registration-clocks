//! One pulse, a reversal, and a second pulse. A fresh run returns just
//! one bit (quiet by the deadline). The statistical test reads counts only.
use std::f64::consts::TAU;
use std::fmt::Write;
use std::{env, fs, process};

const D: usize = 12;
const STARTS: u64 = 200_000;
const BASE: f64 = 0.76;
const H: f64 = 0.25;
const HEADER: &str = "preparation,probe,minus_quiet,plus_quiet,starts_per_sign";
const SEED: u64 = 0xb790_e324_8e48_376d;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Counts {
    minus: u64,
    plus: u64,
}
#[derive(Debug, PartialEq, Eq)]
struct Grid {
    d: usize,
    n: u64,
    cells: Vec<Counts>,
}
#[derive(Debug, PartialEq, Eq)]
struct Bounds {
    radius: u64,
    states: usize,
    quadratic: usize,
}

fn train_prob(m: usize, amplitudes: &[f64], j: usize) -> (f64, f64) {
    let mut energy = [0.; 2];
    for k in 0..m {
        let omega = TAU * k as f64 / m as f64;
        let (mut x, mut y) = (0., 0.);
        for (i, a) in amplitudes.iter().enumerate() {
            let (s, c) = (omega * i as f64).sin_cos();
            x += a * c;
            y += a * s;
        }
        let (s, c) = (omega * j as f64).sin_cos();
        let (re, im) = (c * x + s * y, s * x - c * y);
        energy[0] += (re - 1.).powi(2) + im * im;
        energy[1] += (re + 1.).powi(2) + im * im;
    }
    let [p, q] = energy.map(|z| (1. + H).powf(-(BASE + 1. + z / m as f64)));
    (p, q)
}

// One three-coordinate preparation, plus a fourth pulse to keep the
// total signal energy at one. Independent challenge after preparation.
const FACE_HEADER: &str = "x4,y4,z4,probe,minus_quiet,plus_quiet,starts_per_sign";
const PAIRS: usize = (5 * 5 * 5 - 3 * 3 * 3) * 3;

fn radius(pairs: usize, n: u64) -> u64 {
    let k = (80 * pairs).next_power_of_two().ilog2() as u128;
    let target = (k * n as u128).div_ceil(2);
    let r = target.isqrt();
    (if r * r == target { r } else { r + 1 }) as u64
}

fn faces_csv() -> String {
    let mut out = format!("{FACE_HEADER}\n");
    let n = 40000;
    let mut rng = Random(SEED + 4);
    for x in -2i32..=2 {
        for y in -2i32..=2 {
            for z in -2i32..=2 {
                let point = [x, y, z];
                if !point.iter().any(|a| a.abs() == 2) {
                    continue;
                }
                let [a, b, c] = point.map(|v| v as f64 / 4.);
                let signal = [a, b, c, (1. - a * a - b * b - c * c).sqrt()];
                for j in 0..3 {
                    let (p, q) = train_prob(D, &signal, j);
                    let (u, v) = (rng.quiet(p, n), rng.quiet(q, n));
                    writeln!(out, "{x},{y},{z},{j},{u},{v},{n}").unwrap();
                }
            }
        }
    }
    out
}

#[derive(Debug)]
struct Faces {
    n: u64,
    r: u64,
    passed: usize,
}
fn faces(src: &str) -> Result<Faces, String> {
    let mut rows = src.lines();
    if rows.next() != Some(FACE_HEADER) {
        return Err(format!("expected header {FACE_HEADER}"));
    }
    let mut seen = std::collections::BTreeSet::new();
    let (mut n, mut passed) = (0, 0);
    for (i, line) in rows.enumerate() {
        let fields = line
            .split(',')
            .map(|x| x.trim().parse::<i64>())
            .collect::<Result<Vec<_>, _>>()
            .map_err(|_| format!("non-integer at line {}", i + 2))?;
        let [x, y, z, j, a, b, m] = fields[..] else {
            return Err("expected seven columns".into());
        };
        let point = [x, y, z];
        if point.iter().any(|v| !(-2..=2).contains(v))
            || !point.iter().any(|&v| v == 2 || v == -2)
            || !(0..3).contains(&j)
            || !seen.insert((point, j))
            || !(1..=1_000_000_000_000_000).contains(&m)
            || !(0..=m).contains(&a)
            || !(0..=m).contains(&b)
            || (n != 0 && m != n)
        {
            return Err(format!("invalid face grid or counts at line {}", i + 2));
        }
        n = m;
        let v = point[j as usize];
        if v.abs() == 2 {
            let (high, low) = if v > 0 { (a, b) } else { (b, a) };
            let r = radius(PAIRS, n as u64) as i64;
            // With H=1/4, 4 log(1+H) <= 1. For a response changing
            // by at most 2 times sup distance we need margin > 1/4.
            if low > r && 3 * (high - r) > 4 * (low + r) {
                passed += 1;
            }
        }
    }
    if seen.len() != PAIRS {
        return Err("incomplete grid of 98 preparations and three probes".into());
    }
    Ok(Faces {
        n: n as u64,
        r: radius(PAIRS, n as u64),
        passed,
    })
}

impl Grid {
    // 2*d*d means, each with two tails. Take the least integer k with
    // 2^k >= 80*d*d, then the least integer r with 2*r*r >= k*n.
    // No rounding in comparisons that decide a dimension bound.
    fn bounds(&self) -> Bounds {
        let r = radius(self.d * self.d, self.n) as u128;
        let mut result = Bounds {
            radius: r as u64,
            states: 0,
            quadratic: 0,
        };
        for size in 1..=self.d {
            let (mut raw, mut log) = (true, true);
            for i in 0..size {
                let diag = self.cells[i * self.d + i];
                let low = (diag.minus.abs_diff(diag.plus) as u128).saturating_sub(2 * r);
                let upper = diag.minus.max(diag.plus) as u128 + r;
                let mut lower = self.n as u128;
                let mut high = 0;
                for j in 0..size {
                    let c = self.cells[i * self.d + j];
                    let l = (c.minus.min(c.plus) as u128).saturating_sub(r);
                    log &= l > 0;
                    if i != j {
                        lower = lower.min(l);
                        high += c.minus.abs_diff(c.plus) as u128 + 2 * r;
                    }
                }
                raw &= low > high;
                log &= lower * low > upper * high;
            }
            if raw {
                result.states = size;
            }
            if log {
                result.quadratic = size;
            }
            // A failed leading submatrix cannot pass when enlarged.
            if !raw && !log {
                break;
            }
        }
        result
    }
    fn csv(&self) -> String {
        let mut s = format!("{HEADER}\n");
        for (i, c) in self.cells.iter().enumerate() {
            writeln!(
                s,
                "{},{},{},{},{}",
                i / self.d,
                i % self.d,
                c.minus,
                c.plus,
                self.n
            )
            .unwrap();
        }
        s
    }
    fn parse(src: &str) -> Result<Self, String> {
        let mut lines = src.lines();
        if lines.next() != Some(HEADER) {
            return Err(format!("expected header {HEADER}"));
        }
        let mut records = Vec::new();
        let mut d = 0;
        let mut n = 0;
        for (idx, row) in lines.enumerate() {
            let fields = row
                .split(',')
                .map(|x| x.trim().parse::<u64>())
                .collect::<Result<Vec<_>, _>>()
                .map_err(|_| format!("non-integer at line {}", idx + 2))?;
            let [i, j, a, b, m] = fields[..] else {
                return Err(format!("five columns required at line {}", idx + 2));
            };
            if i >= 256
                || j >= 256
                || m == 0
                || m > 1_000_000_000_000_000
                || a > m
                || b > m
                || (n != 0 && m != n)
            {
                return Err(format!(
                    "invalid index, count or unequal denominators at line {}",
                    idx + 2
                ));
            }
            n = m;
            d = d.max(i.max(j) as usize + 1);
            records.push((i as usize, j as usize, Counts { minus: a, plus: b }));
            if records.len() > 256 * 256 {
                return Err("too many cells".into());
            }
        }
        if d == 0 || records.len() != d * d {
            return Err("need a complete square grid from index 0".into());
        }
        let mut cells = vec![Counts::default(); d * d];
        let mut seen = vec![false; d * d];
        for (i, j, c) in records {
            let index = i * d + j;
            if seen[index] {
                return Err(format!("duplicate cell ({i},{j})"));
            }
            seen[index] = true;
            cells[index] = c;
        }
        Ok(Self { d, n, cells })
    }
}

// Rotate a unit pulse, conjugate the phases, evolve to the chosen delay
// and add or subtract a copy of the original pulse. Each mode carries
// 1/m of the pulse energy. The fixed orthogonal spectator contributes 1.
fn experiment(m: usize, prep: f64, probe: f64, kick: bool) -> (f64, f64) {
    let mut energy = [0.; 2];
    for k in 0..m {
        let omega = TAU * k as f64 / m as f64;
        let (a, b) = (omega * prep).sin_cos();
        let (s, c) = (omega * probe).sin_cos();
        let (re, im) = (c * b + s * a, s * b - c * a);
        let sign = if kick { 1. } else { 0. };
        energy[0] += (re - sign).powi(2) + im * im;
        energy[1] += (re + sign).powi(2) + im * im;
    }
    let [p, q] = energy.map(|z| (1. + H).powf(-(BASE + 1. + z / m as f64)));
    (p, q)
}
fn kernel(m: usize, lag: f64) -> f64 {
    (0..m).map(|k| (TAU * k as f64 * lag).cos()).sum::<f64>() / m as f64
}

struct Random(u64);
impl Random {
    fn bits(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn quiet(&mut self, prob: f64, n: u64) -> u64 {
        let threshold = (prob * (1u64 << 53) as f64).round() as u64;
        (0..n)
            .map(|_| u64::from(self.bits() >> 11 < threshold))
            .sum()
    }
}
fn simulate(m: usize, d: usize, n: u64, kick: bool, seed: u64) -> Grid {
    let mut rng = Random(seed);
    let mut cells = Vec::with_capacity(d * d);
    for i in 0..d {
        for j in 0..d {
            let (p, q) = experiment(m, i as f64, j as f64, kick);
            cells.push(Counts {
                minus: rng.quiet(p, n),
                plus: rng.quiet(q, n),
            });
        }
    }
    Grid { d, n, cells }
}
fn summary(name: &str, g: &Grid) {
    let b = g.bounds();
    println!(
        "{name:12} {:3} {:9} {:7} {:8} {:10}",
        g.d, g.n, b.radius, b.states, b.quadratic
    );
}
fn scenario(name: &str) -> Result<Grid, String> {
    let (m, n, kick, offset) = match name {
        "echo" => (D, STARTS, true, 0),
        "repeat" => (3, STARTS, true, 1),
        "no_kick" => (D, STARTS, false, 2),
        "small" => (D, 1000, true, 3),
        _ => return Err(format!("unknown synthetic case {name}")),
    };
    Ok(simulate(m, D, n, kick, SEED + offset))
}
fn run(args: &[String]) -> Result<(), String> {
    let head = "case           d         n  radius   states  quadratic";
    match args {
        [flag] if flag=="--faces" => print!("{}",faces_csv()),
        [flag,file] if flag=="--face-counts"=>{
            let f=faces(&fs::read_to_string(file).map_err(|e|e.to_string())?)?;
            println!("Boundary test. H=0.25, assumed contrast Lipschitz bound 2 in sup norm.");
            println!("n={} radius={} passed={}/150",f.n,f.r,f.passed);
            if f.passed==150 {
                println!("At least 3 continuous coordinates at 95% confidence under the stated assumptions.");
            }else{ println!("Inconclusive."); }
        }
        [flag, file] if flag == "--counts" => {
            let grid = Grid::parse(&fs::read_to_string(file).map_err(|e| e.to_string())?)?;
            println!("{head}");
            summary("input", &grid);
            println!("Lower bounds per grid at 95% confidence under the stated assumptions. Zero means inconclusive.");
        }
        [flag] if flag == "--csv" => print!("{}", scenario("echo")?.csv()),
        [flag, name] if flag == "--csv" => print!("{}", scenario(name)?.csv()),
        [] => {
            println!(
                "Synthetic. Per-grid 95% lower bounds. Zero means inconclusive. H={H}, a0={BASE}."
            );
            println!("{head}");
            for name in ["echo", "repeat", "no_kick", "small"] {
                summary(name, &scenario(name)?);
            }
            println!("\nPopulation probabilities on the matched and first unmatched delays.");
            for j in 0..=1 {
                let (a, b) = experiment(D, 0., j as f64, true);
                println!(
                    "delay {j}  minus {a:.8}  plus {b:.8}  raw {:+.8}  log_contrast {:+.8}",
                    a - b,
                    (a.ln() - b.ln()) / (4. * H.ln_1p())
                );
            }
            println!("\nMode count and mean squared contrast on one complete grid.");
            for m in [3, 12, 48, 192] {
                let moment = (0..m)
                    .map(|j| kernel(m, j as f64 / m as f64).powi(2))
                    .sum::<f64>()
                    / m as f64;
                println!("{m:3}  {moment:.9}");
            }
        }
        _ => {
            return Err(
                "usage: timing_echo [--csv [echo|repeat|no_kick|small] | --counts FILE | --faces | --face-counts FILE]".into(),
            )
        }
    }
    Ok(())
}
fn main() {
    if let Err(e) = run(&env::args().skip(1).collect::<Vec<_>>()) {
        eprintln!("{e}");
        process::exit(2);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn close(x: f64, y: f64) {
        assert!((x - y).abs() < 1e-11, "{x} != {y}");
    }
    fn read(m: usize, i: f64, j: f64) -> f64 {
        let (p, q) = experiment(m, i, j, true);
        (p.ln() - q.ln()) / (4. * H.ln_1p())
    }
    #[test]
    fn return_is_a_delay_comparison() {
        for m in [1, 3, 12, 23] {
            for i in 0..2 * m {
                for j in 0..2 * m {
                    close(
                        read(m, i as f64, j as f64),
                        if i % m == j % m { 1. } else { 0. },
                    );
                }
            }
            close(read(m, 2.25, 2.75), kernel(m, 0.5 / m as f64));
            let (a, b) = experiment(m, 0.3, 1.7, false);
            close(a, b);
            close(a, (1. + H).powf(-BASE - 2.));
        }
    }
    #[test]
    fn fixed_speed_and_fixed_period() {
        for m in [4, 16, 64, 128] {
            close(kernel(m, 0.), 1.);
            close(kernel(m, 1. / m as f64), 0.);
            for i in -20..=20 {
                let t = i as f64 / 10.;
                let dist = (kernel(m, t / m as f64) - kernel(m, (t + 0.001) / m as f64)).abs();
                assert!(dist <= TAU * 0.001);
            }
        }
    }
    fn read_train(m: usize, amplitudes: &[f64], j: usize) -> f64 {
        let (p, q) = train_prob(m, amplitudes, j);
        (p.ln() - q.ln()) / (4. * H.ln_1p())
    }
    #[test]
    fn boundary_test_and_negative_control() {
        let csv = faces_csv();
        assert_eq!(faces(&csv).unwrap().passed, 150);
        let mut bad = format!("{FACE_HEADER}\n");
        for row in csv.lines().skip(1) {
            let mut f: Vec<_> = row.split(',').collect();
            if f[3] == "2" {
                f[4] = f[5];
            }
            bad.push_str(&f.join(","));
            bad.push('\n');
        }
        assert_eq!(faces(&bad).unwrap().passed, 100);
        assert!(faces(&format!("{csv}{}\n", csv.lines().nth(1).unwrap())).is_err());
        assert!(faces(csv.trim_end().rsplit_once('\n').unwrap().0).is_err());
    }
    #[test]
    fn superpositions_and_aliases() {
        let a = [-0.7, 0.11, 0., -0.05, 0.6, 0.45, 0.1];
        for (j, &x) in a.iter().enumerate() {
            close(read_train(12, &a, j), x);
            close(read_train(3, &a, j), a.iter().skip(j % 3).step_by(3).sum());
        }
    }
    #[test]
    fn integer_budget_and_positive_denominators() {
        for n in [1, 7, 1000, 200000, 1_000_000_000_000_000] {
            let g = Grid {
                n,
                d: D,
                cells: vec![Counts { minus: n, plus: 0 }; D * D],
            };
            let b = g.bounds();
            let r = b.radius as u128;
            assert!(2 * r * r >= 14 * n as u128 && 2 * (r - 1) * (r - 1) < 14 * n as u128);
            assert_eq!(b.quadratic, 0);
        }
    }
    #[test]
    fn finite_and_repeating_controls() {
        for (m, kick, want) in [(D, true, D), (3, true, 3), (D, false, 0)] {
            let b = simulate(m, D, STARTS, kick, SEED + 19).bounds();
            assert_eq!((b.states, b.quadratic), (want, want));
        }
    }
    #[test]
    fn csv_validation() {
        let g = simulate(4, 4, 500, true, SEED + 12);
        assert_eq!(Grid::parse(&g.csv()).unwrap(), g);
        for rows in [
            "",
            "0,1,2,3,4",
            "0,0,11,3,10",
            "0,0,1,2,3\n0,0,1,2,3\n1,1,1,2,3\n0,1,2,2,3",
            "0,0,1,1,2\n0,1,1,1,3\n1,0,1,1,2\n1,1,1,1,2",
            "0,0,0,0,0",
            "-1,0,1,1,1",
        ] {
            assert!(Grid::parse(&format!("{HEADER}\n{rows}")).is_err());
        }
    }
}
