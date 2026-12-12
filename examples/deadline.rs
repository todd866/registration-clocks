//! Probe at the earlier of the first visible change and a fixed deadline.
//! Simulated data only. No trial is discarded for not having a visible event.
#[derive(Clone, Copy, Default, Debug)]
struct Cells {
    a: f64,
    b: f64,
    c: f64,
    d: f64,
}
impl Cells {
    fn start() -> Self {
        Self {
            d: 1.,
            ..Default::default()
        }
    }
    fn x(self) -> f64 {
        self.a - self.b
    }
    fn y(self) -> f64 {
        self.b + self.c
    }
    fn hit(self) -> f64 {
        self.a + self.b
    }
    fn step(self, v: f64, s: f64) -> Self {
        assert!(v >= 0. && s >= 0. && v + s <= 1.);
        Self {
            a: self.a + self.d * v,
            b: self.b + self.c * v,
            c: self.c * (1. - v - s) + self.d * s,
            d: self.d * (1. - v - s) + self.c * s,
        }
    }
    fn read(self, e: f64) -> Self {
        Self {
            a: self.a * (1. - e) + self.b * e,
            b: self.b * (1. - e) + self.a * e,
            c: self.c * (1. - e) + self.d * e,
            d: self.d * (1. - e) + self.c * e,
        }
    }
    fn observe(&mut self, hit: bool, opposite: bool) {
        let m = match (hit, opposite) {
            (true, true) => &mut self.a,
            (true, false) => &mut self.b,
            (false, true) => &mut self.c,
            (false, false) => &mut self.d,
        };
        *m += 1.;
    }
    fn proportions(self) -> Self {
        let n = self.hit() + self.c + self.d;
        Self {
            a: self.a / n,
            b: self.b / n,
            c: self.c / n,
            d: self.d / n,
        }
    }
}
fn fit(a: Cells, b: Cells) -> (f64, f64) {
    assert!((a.x() - b.x()).abs() > 1e-12, "no separation");
    let k = (a.y() - b.y()) / (a.x() - b.x());
    (k, a.y() - k * a.x())
}
fn schedule(n: usize, k: f64, e: f64) -> Cells {
    // Deliberately nonstationary and independent of the Monte Carlo generator.
    (0..n)
        .fold(Cells::start(), |x, i| {
            let v = 0.14 / (1. + 0.15 * i as f64);
            x.step(v, k * v)
        })
        .read(e)
}
struct Rng(u64);
impl Rng {
    fn u(&mut self) -> f64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        let x = self.0.wrapping_mul(2685821657736338717);
        ((x >> 12) as f64 + 0.5) / (1u64 << 52) as f64
    }
}
#[derive(Clone, Copy)]
struct Trial {
    mu: f64,
    age: u64,
    width: u64,
    p: f64,
    r: f64,
    error: f64,
}
fn experiment(cfg: Trial, trials: usize, seed: u64) -> Cells {
    let Trial {
        mu,
        age,
        width,
        p,
        r,
        error,
    } = cfg;
    assert!(mu > 1. && width > 0 && [p, r, error].iter().all(|x| (0.0..=1.0).contains(x)));
    let mut rng = Rng(seed);
    let mut obs = Cells::default();
    for _ in 0..trials {
        // Start renewals at zero. Prepare the hidden relation at age.
        // Count only in (age,age+width]. No restart of the clock at age.
        let mut t = 0u64;
        let mut opposite = false;
        let mut hit = false;
        loop {
            let wait = (-rng.u().ln() / (mu - 1.)).exp_m1().ceil() as u64;
            t = t.saturating_add(wait.max(1));
            if t > age + width {
                break;
            }
            if t <= age {
                continue;
            }
            if rng.u() < p {
                hit = true;
                opposite = !opposite;
                break;
            }
            if rng.u() < r {
                opposite = !opposite;
            }
        }
        obs.observe(hit, opposite ^ (rng.u() < error));
    }
    obs.proportions()
}
const BASE: Trial = Trial {
    mu: 1.76,
    age: 0,
    width: 8,
    p: 0.5,
    r: 0.6,
    error: 0.,
};
fn main() {
    let n = 200_000;
    println!("Synthetic. {n} independent preparations per row. p=0.5, r=0.6, error=0.");
    println!("mu   age width     A       B       C       D      hit-only B/X   all (B+C)/X");
    for (i, (mu, age, width)) in [
        (1.76, 0, 1),
        (1.76, 0, 8),
        (1.76, 0, 128),
        (1.76, 256, 64),
        (2.59, 0, 8),
        (2.59, 256, 64),
    ]
    .into_iter()
    .enumerate()
    {
        let m = experiment(
            Trial {
                mu,
                age,
                width,
                ..BASE
            },
            n,
            3600 + i as u64,
        );
        println!(
            "{mu:.2} {age:3}   {width:3}    {:.5} {:.5} {:.5} {:.5}     {:.5}       {:.5}",
            m.a,
            m.b,
            m.c,
            m.d,
            m.b / m.x(),
            m.y() / m.x()
        );
    }
    println!("\nCalibration. Fresh clock, mu=1.76. Actual k=0.6, error=0.08.");
    let [first, second, third] = [1, 128, 8].map(|width| {
        experiment(
            Trial {
                width,
                error: 0.08,
                ..BASE
            },
            n,
            712 + width,
        )
    });
    let (k, e) = fit(first, second);
    println!("deadlines 1 and 128: k={k:.5} error={e:.5}");
    println!(
        "held-out 8: Y predicted={:.5} observed={:.5}",
        e + k * third.x(),
        third.y()
    );
    let bad = experiment(
        Trial {
            width: 8,
            error: 0.08,
            r: 0.1,
            ..BASE
        },
        n,
        921,
    );
    println!(
        "changed switch rule at 8 (r=.1): predicted={:.5} observed={:.5}",
        e + k * bad.x(),
        bad.y()
    );
    let (ks, es) = fit(schedule(1, 0.6, 0.08), schedule(50, 0.6, 0.08));
    println!("varying hazard, exact propagation: k={ks:.8} error={es:.8}");
}
#[cfg(test)]
mod tests {
    use super::*;
    fn close(a: f64, b: f64) {
        assert!((a - b).abs() < 1e-10, "{a} vs {b}");
    }
    #[test]
    fn balance_across_deadlines() {
        for k in [0., 0.1, 0.5, 1., 2.] {
            let (a, b) = (schedule(1, k, 0.07), schedule(128, k, 0.07));
            let (f, g) = fit(a, b);
            close(f, k);
            close(g, 0.07);
            for n in 0..64 {
                let c = schedule(n, k, 0.07);
                close(c.y(), g + f * c.x());
                close(c.hit() + c.c + c.d, 1.);
            }
        }
    }
    #[test]
    fn detection_alias() {
        let m = |l: f64, p: f64, r: f64| Cells::start().step(l * p, l * (1. - p) * r);
        let a = m(0.5, 0.5, 0.5);
        let b = m(0.75, 1. / 3., 0.25);
        close(a.x(), b.x());
        close(a.y(), b.y());
        close(a.d, b.d);
    }
    #[test]
    fn one_bin_and_no_silent_control() {
        let m = experiment(Trial { width: 1, ..BASE }, 100000, 413);
        close(m.b, 0.);
        assert!((m.y() / m.x() - 0.6).abs() < 0.025);
        let none = experiment(Trial { r: 0., ..BASE }, 50000, 63);
        close(none.y(), 0.);
    }
    #[test]
    fn noisy_held_out_deadline() {
        let at = |width| {
            experiment(
                Trial {
                    width,
                    error: 0.08,
                    ..BASE
                },
                100000,
                206 + width,
            )
        };
        let (k, e) = fit(at(1), at(128));
        assert!((k - 0.6).abs() < 0.035 && (e - 0.08).abs() < 0.012);
        let held = at(8);
        assert!((held.y() - e - k * held.x()).abs() < 0.012);
    }
}
