//! One undirected graph for both processes. Stop at the second report.
//! A complete fresh interval and two continuations are integrated between
//! exact CTMC jumps, with report hazards evaluated independently of fit.
use std::fmt::Write;
const A: f64 = 0.76;
const H: f64 = 6.;
const SEED: u64 = 0x1af3_9517_b1e2_eb19;
const NONE: usize = usize::MAX;
struct Random(u64);
impl Random {
    fn bits(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn exponential(&mut self) -> f64 {
        -(((self.bits() >> 12) as f64 + 0.5) / ((1u64 << 52) as f64)).ln()
    }
    fn index(&mut self, n: usize) -> usize {
        let n = n as u64;
        let bound = n.wrapping_neg() % n;
        loop {
            let z = self.bits() as u128 * n as u128;
            if z as u64 >= bound {
                return (z >> 64) as usize;
            }
        }
    }
}
#[derive(Clone, Copy)]
enum Shape {
    Cube,
    Ring,
}
struct Graph {
    n: usize,
    k: usize,
    to: Vec<usize>,
    back: Vec<usize>,
}
impl Graph {
    fn new(n: usize, k: usize, shape: Shape) -> Self {
        assert!(k > 0 && k < n && k.is_multiple_of(2));
        let mut to = Vec::with_capacity(n * k);
        let mut back = Vec::with_capacity(n * k);
        if matches!(shape, Shape::Cube) {
            assert_eq!(n, 1 << k);
        }
        for v in 0..n {
            for j in 0..k {
                let (w, b) = match shape {
                    Shape::Cube => (v ^ (1 << j), j),
                    Shape::Ring => {
                        let r = j / 2 + 1;
                        ((v + if j % 2 == 0 { r } else { n - r }) % n, j ^ 1)
                    }
                };
                to.push(w);
                back.push(w * k + b);
            }
        }
        Self { n, k, to, back }
    }
}
#[derive(Clone)]
struct Live {
    list: Vec<usize>,
    on: Vec<bool>,
}
impl Live {
    fn fresh(n: usize) -> Self {
        Self {
            list: (0..n).collect(),
            on: vec![true; n],
        }
    }
    fn fraction(&self) -> f64 {
        self.list.len() as f64 / self.on.len() as f64
    }
    fn lose(&mut self, g: &Graph, rng: &mut Random) {
        // Each live unit polls one uniformly chosen neighbour at rate 1.
        let i = rng.index(self.list.len());
        let v = self.list[i];
        if self.on[g.to[v * g.k + rng.index(g.k)]] {
            self.on[v] = false;
            self.list.swap_remove(i);
        }
    }
    fn wake(&mut self, v: usize) {
        if !self.on[v] {
            self.on[v] = true;
            self.list.push(v);
        }
    }
}
// Current boundary of the first report. Only arcs from a notified unit
// to an unnotified unit can deliver new information. Each fires at
// laboratory rate 1/k. An inactive unit can still forward a report.
struct Wave {
    heard: Vec<bool>,
    arcs: Vec<usize>,
    pos: Vec<usize>,
}
impl Wave {
    fn new(g: &Graph, s: usize) -> Self {
        let mut w = Self {
            heard: vec![false; g.n],
            arcs: Vec::new(),
            pos: vec![NONE; g.n * g.k],
        };
        w.inform(g, s);
        w
    }
    fn inform(&mut self, g: &Graph, v: usize) {
        assert!(!self.heard[v]);
        self.heard[v] = true;
        for id in v * g.k..(v + 1) * g.k {
            if self.heard[g.to[id]] {
                let rev = g.back[id];
                let j = self.pos[rev];
                self.arcs.swap_remove(j);
                if j < self.arcs.len() {
                    self.pos[self.arcs[j]] = j;
                }
                self.pos[rev] = NONE;
            } else {
                self.pos[id] = self.arcs.len();
                self.arcs.push(id);
            }
        }
    }
    fn advance(&mut self, g: &Graph, rng: &mut Random) -> usize {
        let id = self.arcs[rng.index(self.arcs.len())];
        let v = g.to[id];
        self.inform(g, v);
        v
    }
}
// Return integrated report hazard. No second pulse is needed to
// determine whether a second report occurs before the horizon.
fn exposure(
    g: &Graph,
    mut x: Live,
    source: Option<usize>,
    c: f64,
    mut time: f64,
    rng: &mut Random,
) -> f64 {
    let mut w = source.map(|s| Wave::new(g, s));
    let mut hazard = 0.;
    loop {
        let loss = x.list.len() as f64;
        let spread = w
            .as_ref()
            .map_or(0., |v| v.arcs.len() as f64 / (c * g.k as f64));
        let rate = loss + spread;
        let dt = rng.exponential() / rate;
        hazard += A * x.fraction() * time.min(dt);
        if dt >= time {
            return hazard;
        }
        time -= dt;
        if spread > 0. && ((rng.bits() >> 12) as f64 + 0.5) * rate >= loss * ((1u64 << 52) as f64) {
            let v = w.as_mut().unwrap().advance(g, rng);
            x.wake(v);
        } else {
            x.lose(g, rng);
        }
    }
}

#[derive(Default)]
struct Stats {
    n: usize,
    sum: f64,
    sq: f64,
}
impl Stats {
    fn add(&mut self, v: f64) {
        self.n += 1;
        self.sum += v;
        self.sq += v * v;
    }
    fn avg(&self) -> f64 {
        self.sum / self.n as f64
    }
    fn se(&self) -> f64 {
        ((self.sq / self.n as f64 - self.avg().powi(2)).max(0.) / (self.n - 1) as f64).sqrt()
    }
}
struct Trial {
    zero: f64,
    off: f64,
    relay: f64,
    reset: f64,
}
fn trial(g: &Graph, c: f64, h: f64, rng: &mut Random) -> Trial {
    let mut x = Live::fresh(g.n);
    let mut hazard = 0.;
    let stop = rng.exponential();
    let mut left = h;
    while left > 0. {
        let dt = (rng.exponential() / x.list.len() as f64).min(left);
        let intensity = A * x.fraction();
        if hazard + dt * intensity >= stop {
            let width = left - (stop - hazard) / intensity;
            let source = x.list[rng.index(x.list.len())];
            let cont = exposure(g, x.clone(), None, c, width, rng);
            let a = stop + cont;
            let zero = (-a).exp();
            let off = a * zero;
            // Control variate: conditional exactly-one probability for the
            // no-wave process, plus the post-first difference, zero on
            // trials that never reached the first report.
            let baseline = (-cont).exp();
            let relay = off + ((-exposure(g, x, Some(source), c, width, rng)).exp() - baseline);
            let reset =
                off + ((-exposure(g, Live::fresh(g.n), None, c, width, rng)).exp() - baseline);
            return Trial {
                zero,
                off,
                relay,
                reset,
            };
        }
        hazard += dt * intensity;
        left -= dt;
        if left > 0. {
            x.lose(g, rng);
        }
    }
    let zero = (-hazard).exp();
    let off = hazard * zero;
    Trial {
        zero,
        off,
        relay: off,
        reset: off,
    }
}
fn experiment(g: &Graph, m: usize, c: f64, seed: u64) -> [Stats; 5] {
    let mut rng = Random(seed);
    let mut out: [Stats; 5] = Default::default();
    for _ in 0..m {
        let r = trial(g, c, H, &mut rng);
        for (s, x) in out
            .iter_mut()
            .zip([r.zero, r.relay, r.reset, r.off, r.relay - r.off])
        {
            s.add(x);
        }
    }
    out
}
fn main() {
    let mut out = String::new();
    writeln!(
        out,
        "Synthetic. H=6, a=0.76. Each directed recovery rate is 1/k in laboratory time."
    )
    .unwrap();
    writeln!(out,"N       k  graph   starts    P0        P1        se(P1)    reset     off       P1-off    se(diff)").unwrap();
    for (k, m) in [
        (4, 12000),
        (6, 8000),
        (8, 6000),
        (10, 4000),
        (12, 2500),
        (14, 1200),
    ] {
        let n = 1 << k;
        for (j, shape) in [Shape::Cube, Shape::Ring].into_iter().enumerate() {
            let g = Graph::new(n, k, shape);
            let c = 1. / (n as f64).sqrt();
            let [z, p, b, f, d] = experiment(&g, m, c, SEED + n as u64 + j as u64);
            writeln!(
                out,
                "{n:5}  {k:2}  {}   {m:5}    {:.6}  {:.6}  {:.6}  {:.6}  {:.6}  {:+.6}  {:.6}",
                if j == 0 { "cube" } else { "ring" },
                z.avg(),
                p.avg(),
                p.se(),
                b.avg(),
                f.avg(),
                d.avg(),
                d.se()
            )
            .unwrap();
        }
    }
    writeln!(
        out,
        "\nFixed degree 2. No report or activation in final active-fraction calculation."
    )
    .unwrap();
    writeln!(
        out,
        "N     starts    active     protected    S(1)      S(6)      S(16)"
    )
    .unwrap();
    for (n, m) in [(32, 5000), (128, 3000), (512, 1500), (2048, 800)] {
        let (active, safe) = jam(&Graph::new(n, 2, Shape::Ring), m);
        let (s1, s6, s16) = cycle_check(n, m);
        writeln!(
            out,
            "{n:4}   {m:5}    {active:.6}   {safe:.6}     {s1:.6}  {s6:.6}  {s16:.6}"
        )
        .unwrap();
    }
    writeln!(
        out,
        "Lomax fresh survival                           {:.6}  {:.6}  {:.6}",
        2f64.powf(-A),
        7f64.powf(-A),
        17f64.powf(-A)
    )
    .unwrap();
    print!("{out}");
}

// Fresh starts without reports until absorption: each undirected edge
// can matter only at its first firing. All edge rates are equal.
fn jam(g: &Graph, reps: usize) -> (f64, f64) {
    let mut edges: Vec<_> = (0..g.to.len()).filter(|&j| j < g.back[j]).collect();
    let mut rng = Random(SEED + 21);
    let (mut active, mut protected) = (0usize, 0usize);
    for _ in 0..reps {
        let mut alive = vec![true; g.n];
        let mut safe = vec![true; g.n];
        for i in (0..edges.len()).rev() {
            let j = rng.index(i + 1);
            edges.swap(i, j);
            let e = edges[i];
            let (u, v) = (e / g.k, g.to[e]);
            let loser = if rng.bits() & 1 == 0 { u } else { v };
            safe[loser] = false;
            if alive[u] && alive[v] {
                alive[loser] = false;
            }
        }
        assert!(safe.iter().zip(&alive).all(|(&s, &a)| !s || a));
        active += alive.iter().filter(|&&x| x).count();
        protected += safe.iter().filter(|&&x| x).count();
    }
    let d = (g.n * reps) as f64;
    (active as f64 / d, protected as f64 / d)
}

fn cycle_check(n: usize, m: usize) -> (f64, f64, f64) {
    let g = Graph::new(n, 2, Shape::Ring);
    let mut rng = Random(SEED + 10);
    let (mut s1, mut s2, mut s3) = (0., 0., 0.);
    for _ in 0..m {
        let mut x = Live::fresh(n);
        let mut z = 0.;
        for (width, acc) in [(1., &mut s1), (5., &mut s2), (10., &mut s3)] {
            let mut left: f64 = width;
            while left > 0. {
                let dt = rng.exponential() / x.list.len() as f64;
                z += A * x.fraction() * left.min(dt);
                left -= dt;
                if left > 0. {
                    x.lose(&g, &mut rng);
                }
            }
            *acc += (-z).exp();
        }
    }
    let d = m as f64;
    (s1 / d, s2 / d, s3 / d)
}

#[cfg(test)]
mod tests {
    use super::*;
    // An independent finite-state check. Enumerate every live mask and
    // first-wave mask. Uniformise at a constant proposal rate. Drop paths
    // at the second event; weight transitions by the Poisson count law.
    fn exact_four() -> (f64, f64) {
        let g = Graph::new(4, 2, Shape::Ring);
        let c = 0.5;
        let rate = 4. + 4. / c + A;
        let mut mass = [0.; 256];
        mass[15] = 1.;
        let mut wt = (-rate * H).exp();
        let (mut z, mut p) = (0., 0.);
        for step in 1..=300 {
            let mut next = [0.; 256];
            for (state, &m) in mass.iter().enumerate() {
                if m == 0. {
                    continue;
                }
                let (live, heard) = (state & 15, state >> 4);
                if heard == 0 {
                    z += wt * m;
                } else {
                    p += wt * m;
                }
                let mut remain = rate;
                for v in 0..4 {
                    let mask = 1 << v;
                    if live & mask != 0 {
                        remain -= A / 4.;
                        if heard == 0 {
                            next[live + (mask << 4)] += m * A / 4. / rate;
                        }
                    }
                    for &w in &g.to[2 * v..2 * v + 2] {
                        let dest = 1 << w;
                        if live & mask != 0 && live & dest != 0 {
                            remain -= 0.5;
                            next[state - mask] += m * 0.5 / rate;
                        }
                        if heard & mask != 0 && heard & dest == 0 {
                            remain -= 0.5 / c;
                            next[(live | dest) + ((heard | dest) << 4)] += m * 0.5 / c / rate;
                        }
                    }
                }
                assert!(remain >= -1e-12);
                next[state] += m * remain / rate;
            }
            mass = next;
            wt *= rate * H / step as f64;
        }
        (z, p)
    }
    #[test]
    fn simulation_matches_state_enumeration() {
        let (z, p) = exact_four();
        let g = Graph::new(4, 2, Shape::Ring);
        let [s, t, ..] = experiment(&g, 40000, 0.5, SEED);
        assert!((s.avg() - z).abs() < 0.0025);
        assert!((t.avg() - p).abs() < 0.0035);
    }
    #[test]
    fn regular_simple_symmetric() {
        for shape in [Shape::Ring, Shape::Cube] {
            let g = Graph::new(256, 8, shape);
            for i in 0..g.n {
                let mut adj = g.to[i * g.k..(i + 1) * g.k].to_vec();
                adj.sort_unstable();
                adj.dedup();
                assert_eq!(adj.len(), g.k);
                assert!(!adj.contains(&i));
            }
            for j in 0..g.to.len() {
                assert_eq!(g.back[g.back[j]], j);
                assert_eq!(g.to[g.back[j]], j / g.k);
            }
        }
    }
    #[test]
    fn exact_boundary_until_every_unit_hears() {
        for shape in [Shape::Cube, Shape::Ring] {
            let g = Graph::new(64, 6, shape);
            let mut w = Wave::new(&g, 8);
            let mut rng = Random(SEED);
            for k in 1..=64 {
                assert_eq!(w.heard.iter().filter(|&&x| x).count(), k);
                for e in 0..g.to.len() {
                    let open = w.heard[e / g.k] && !w.heard[g.to[e]];
                    assert_eq!(w.pos[e] != NONE, open);
                    if open {
                        assert_eq!(w.arcs[w.pos[e]], e);
                    }
                }
                if k < 64 {
                    w.advance(&g, &mut rng);
                }
            }
            assert!(w.arcs.is_empty());
        }
    }
    #[test]
    fn ring_keeps_active_units() {
        let (x, p) = jam(&Graph::new(256, 2, Shape::Ring), 3000);
        assert!((x - (-1f64).exp()).abs() < 0.005);
        assert!((p - 0.25).abs() < 0.005);
    }
    #[test]
    fn no_two_reactivations_on_same_message() {
        let mut x = Live::fresh(4);
        x.wake(2);
        x.wake(2);
        assert_eq!(x.list.len(), 4);
        let mut w = Wave::new(&Graph::new(4, 2, Shape::Ring), 0);
        let g = Graph::new(4, 2, Shape::Ring);
        let mut rng = Random(SEED);
        let mut delivered = [false; 4];
        for _ in 0..3 {
            let i = w.advance(&g, &mut rng);
            assert!(i != 0 && !delivered[i]);
            delivered[i] = true;
        }
    }
}
