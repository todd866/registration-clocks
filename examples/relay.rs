//! Same competition process, same degree per vertex, two recovery trees.
//! Laboratory link rate = 1. Competition strength = c. Times here are
//! multiplied by c, so each armed directed link fires at rate 1/c.
use std::fmt::Write;
const A: f64 = 0.76;
const H: f64 = 6.;
const SEED: u64 = 0x9f_1a8f_6e3d_01ad;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn unit(&mut self) -> f64 {
        ((self.next() >> 12) as f64 + 0.5) / ((1u64 << 52) as f64)
    }
    fn pick(&mut self, n: usize) -> usize {
        let n = n as u64;
        let bound = n.wrapping_neg() % n;
        loop {
            let z = (self.next() as u128) * (n as u128);
            if z as u64 >= bound {
                return (z >> 64) as usize;
            }
        }
    }
}
#[derive(Clone, Copy)]
enum Shape {
    Branch,
    Comb,
}
struct Tree {
    // Directed arcs for each undirected edge have adjacent IDs.
    outgoing: Vec<Vec<usize>>,
    dest: Vec<usize>,
}
impl Tree {
    fn new(n: usize, shape: Shape) -> Self {
        assert!(n >= 3 && (n + 1).is_power_of_two());
        let mut t = Self {
            outgoing: vec![vec![]; n],
            dest: Vec::new(),
        };
        let m = n / 2;
        for v in 1..n {
            let p = match shape {
                Shape::Branch => (v - 1) / 2,
                Shape::Comb if v < m => v - 1,
                Shape::Comb => (v - m).min(m - 1),
            };
            let id = t.dest.len();
            t.outgoing[p].push(id);
            t.outgoing[v].push(id + 1);
            t.dest.extend([v, p]);
        }
        t
    }
}
struct State<'a> {
    tree: &'a Tree,
    live: Vec<usize>,
    active: Vec<bool>,
    pending: Vec<usize>,
    armed: Vec<bool>,
}
impl<'a> State<'a> {
    fn new(tree: &'a Tree) -> Self {
        let n = tree.outgoing.len();
        Self {
            tree,
            live: (0..n).collect(),
            active: vec![true; n],
            pending: Vec::with_capacity(2 * n),
            armed: vec![false; tree.dest.len()],
        }
    }
    fn arm(&mut self, v: usize, except: Option<usize>) {
        for &arc in &self.tree.outgoing[v] {
            if Some(arc) != except && !self.armed[arc] {
                self.pending.push(arc);
                self.armed[arc] = true;
            }
        }
    }
    fn deliver(&mut self, i: usize) {
        let arc = self.pending.swap_remove(i);
        self.armed[arc] = false;
        let v = self.tree.dest[arc];
        if !self.active[v] {
            self.active[v] = true;
            self.live.push(v);
        }
        // Even a live receiver forwards. Never send straight back.
        self.arm(v, Some(arc ^ 1));
    }
    // A fresh race after every change is equivalent to independent
    // exponential clocks, including links that were already pending.
    fn run(&mut self, rng: &mut Rng, c: f64, h: f64, cap: usize) -> (usize, f64) {
        let mut t = 0.;
        let mut reports = 0;
        let mut first = f64::INFINITY;
        let n = self.active.len() as f64;
        loop {
            let k = self.live.len();
            let loss = (k - 1) as f64 * k as f64 / n;
            let report = A * k as f64 / n;
            let relay = self.pending.len() as f64 / c;
            let rate = loss + report + relay;
            t -= rng.unit().ln() / rate;
            if t > h {
                return (reports, first);
            }
            let roll = rng.unit() * rate;
            if roll < loss {
                // Uniform tie breaking among active pairs is equivalent
                // to a uniform victim. Quiet receivers can wake again.
                let victim = self.live.swap_remove(rng.pick(k));
                self.active[victim] = false;
            } else if roll < loss + report {
                reports += 1;
                if reports == 1 {
                    first = t;
                }
                if reports == cap {
                    return (reports, first);
                }
                let source = self.live[rng.pick(k)];
                self.arm(source, None);
            } else {
                self.deliver(rng.pick(self.pending.len()));
            }
        }
    }
}
fn survival(t: f64) -> f64 {
    (-A * t.ln_1p()).exp()
}
fn limits(h: f64) -> (f64, f64, f64) {
    let s = survival(h);
    let steps = 8192;
    let dx = h / steps as f64;
    let renew = (0..steps)
        .map(|i| {
            let t = (i as f64 + 0.5) * dx;
            A * survival(t) * survival(h - t) / (1. + t)
        })
        .sum::<f64>()
        * dx;
    (s, renew, -s * s.ln())
}
fn paired(n: usize, c: f64, h: f64, trials: usize, seed: u64) -> [f64; 5] {
    let branch = Tree::new(n, Shape::Branch);
    let comb = Tree::new(n, Shape::Comb);
    assert!(branch
        .outgoing
        .iter()
        .zip(&comb.outgoing)
        .all(|(a, b)| a.len() == b.len()));
    let mut rng = Rng(seed);
    let (mut zero, mut one_b, mut one_c, mut discordant) = (0, 0, 0, 0);
    for _ in 0..trials {
        let start = rng.next();
        let (b, tb) = State::new(&branch).run(&mut Rng(start), c, h, 2);
        let (k, tk) = State::new(&comb).run(&mut Rng(start), c, h, 2);
        assert_eq!(tb, tk, "first report changed");
        zero += usize::from(b == 0);
        one_b += usize::from(b == 1);
        one_c += usize::from(k == 1);
        discordant += usize::from((b == 1) != (k == 1));
    }
    let m = trials as f64;
    let diff = (one_c as f64 - one_b as f64) / m;
    let se = ((discordant as f64 / m - diff * diff) / (m - 1.)).sqrt();
    [
        zero as f64 / m,
        one_b as f64 / m,
        one_c as f64 / m,
        diff,
        se,
    ]
}
fn main() {
    let mut s = String::new();
    let (p0, b, g) = limits(H);
    writeln!(
        s,
        "Synthetic fresh starts. H={H} in competition units, a={A}, c=1/sqrt(N)."
    )
    .unwrap();
    writeln!(
        s,
        "Limits P0={p0:.6}  P1 renewal={b:.6}  P1 log-Poisson={g:.6}  gap={:.6}",
        g - b
    )
    .unwrap();
    writeln!(
        s,
        "N      starts    P0        P1_branch  P1_comb   comb-branch  paired_se"
    )
    .unwrap();
    for (n, m) in [
        (63, 16000),
        (255, 12000),
        (1023, 10000),
        (4095, 8000),
        (16383, 6000),
    ] {
        let [z, p, q, d, e] = paired(n, 1. / (n as f64).sqrt(), H, m, SEED + n as u64);
        writeln!(
            s,
            "{n:5}   {m:5}    {z:.6}  {p:.6}   {q:.6}    {d:+.6}    {e:.6}"
        )
        .unwrap();
    }
    writeln!(
        s,
        "\nBranching tree with c=1/depth. Nominal two-unit delay."
    )
    .unwrap();
    writeln!(
        s,
        "Fresh starts per size: 16000. Early T1<=1, late T1>4. Outcome: T2>4."
    )
    .unwrap();
    writeln!(
        s,
        "N       group   count     tree       reset      limit_avg  tree-reset  diff_se"
    )
    .unwrap();
    for n in [255, 1023, 4095] {
        s.push_str(&crossover(n, 16000, SEED + 17 * n as u64));
    }
    print!("{s}");
}

// Conditional test at intermediate speed. Start with no earlier traffic.
// Stop at the first report, launch exactly its wave, and observe the next
// four competition units without resetting the active set.
fn crossover(n: usize, trials: usize, seed: u64) -> String {
    let g = Tree::new(n, Shape::Branch);
    let depth = (n + 1).ilog2() as f64 - 1.;
    let c = 1. / depth;
    let (mut nbin, mut quiet, mut instant, mut forecast) =
        ([0usize; 2], [0usize; 2], [0usize; 2], [0.; 2]);
    let mut rng = Rng(seed);
    for _ in 0..trials {
        let mut state = State::new(&g);
        let (_, s) = state.run(&mut rng, c, f64::INFINITY, 1);
        let i = if s <= 1. {
            0
        } else if s > 4. {
            1
        } else {
            continue;
        };
        let v = state.live[rng.pick(state.live.len())];
        state.arm(v, None);
        let next = state.run(&mut rng, c, 4., 1).0;
        let control = State::new(&g).run(&mut rng, c, 4., 1).0;
        nbin[i] += 1;
        quiet[i] += usize::from(next == 0);
        instant[i] += usize::from(control == 0);
        forecast[i] += survival(s + 2.) * survival(2.) / survival(s);
    }
    let mut out = String::new();
    for i in 0..2 {
        let m = nbin[i] as f64;
        let x = quiet[i] as f64 / m;
        let y = instant[i] as f64 / m;
        let z = forecast[i] / m;
        let se = ((x * (1. - x) + y * (1. - y)) / m).sqrt();
        writeln!(
            out,
            "{n:5}   {:5}  {:5}     {x:.6}   {y:.6}   {z:.6}   {:+.6}   {se:.6}",
            if i == 0 { "early" } else { "late" },
            nbin[i],
            x - y
        )
        .unwrap();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn same_degrees_different_diameter() {
        for d in [3, 4, 7, 9] {
            let n = (1usize << (d + 1)) - 1;
            let branch = Tree::new(n, Shape::Branch);
            let comb = Tree::new(n, Shape::Comb);
            assert_eq!(branch.dest.len(), 2 * (n - 1));
            for i in 0..n {
                assert_eq!(branch.outgoing[i].len(), comb.outgoing[i].len());
                assert!(comb.outgoing[i].len() <= 3);
            }
            assert_eq!(diameter(&branch), 2 * d);
            assert_eq!(diameter(&comb), n / 2 + 1);
        }
    }
    fn diameter(g: &Tree) -> usize {
        let farthest = |start| {
            let mut stack = vec![(start, usize::MAX, 0)];
            let mut best = (0, start);
            while let Some((v, last, k)) = stack.pop() {
                best = best.max((k, v));
                for &e in &g.outgoing[v] {
                    if g.dest[e] != last {
                        stack.push((g.dest[e], v, k + 1));
                    }
                }
            }
            best
        };
        farthest(farthest(0).1).0
    }
    #[test]
    fn pending_coalesces_and_delivers_once_per_edge() {
        for shape in [Shape::Branch, Shape::Comb] {
            let g = Tree::new(63, shape);
            for v in 0..63 {
                let mut state = State::new(&g);
                state.live = vec![v];
                state.active.fill(false);
                state.active[v] = true;
                state.arm(v, None);
                state.arm(v, None);
                let mut deliveries = 0;
                while !state.pending.is_empty() {
                    state.deliver(0);
                    deliveries += 1;
                    assert!(deliveries <= 62);
                }
                assert_eq!(deliveries, 62);
                assert!(state.active.iter().all(|u| *u));
                assert!(state.armed.iter().all(|u| !*u));
            }
        }
    }
    #[test]
    fn overlapping_reports_respect_capacity() {
        let mut rng = Rng(SEED);
        for shape in [Shape::Branch, Shape::Comb] {
            let g = Tree::new(63, shape);
            let mut state = State::new(&g);
            let (count, _) = state.run(&mut rng, 0.3, 100., usize::MAX);
            assert!(count > 2);
            assert_eq!(
                state.pending.len(),
                state.armed.iter().filter(|x| **x).count()
            );
            assert_eq!(
                state.live.len(),
                state.active.iter().filter(|x| **x).count()
            );
            let mut rem = 0;
            while !state.pending.is_empty() {
                state.deliver(0);
                rem += 1;
                assert!(rem <= 2 * 63 * 63);
            }
        }
    }
    #[test]
    fn first_wait_and_zero_counts_match() {
        let [z, b, k, delta, _] = paired(31, 0.1, H, 4000, SEED);
        assert!((z - survival(H)).abs() < 0.035);
        assert!((delta - (k - b)).abs() < 1e-12);
    }
    #[test]
    fn strict_separation_at_positive_horizon() {
        for h in [0.1, 1., 2., 6., 16.] {
            let (p, b, c) = limits(h);
            assert!(b > 0. && b < c && c < 1. - p);
        }
    }
    #[test]
    fn delay_reverses_sign_at_two() {
        let p = |s: f64| survival(s + 2.) * survival(2.) / survival(s);
        assert!(p(1.) < survival(4.) && p(5.) > survival(4.));
        assert!((p(2.) - survival(4.)).abs() < 1e-14);
    }
}
