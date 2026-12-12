//! Two readings of a renewal clock, in discrete laboratory bins.
//! No recordings, network, fitting or random numbers are needed for the recursion.
mod whole;
use std::f64::consts::PI;

struct Renewal {
    survival: Vec<f64>,
    wait: Vec<f64>,
    renewal: Vec<f64>,
}
impl Renewal {
    // Positive integer waits. U(0)=1 records a fresh preparation.
    fn new(n: usize, s: impl Fn(usize) -> f64) -> Self {
        let survival: Vec<_> = (0..=n).map(s).collect();
        assert_eq!(survival[0], 1.);
        let mut wait = vec![0.; n + 1];
        let mut renewal = vec![0.; n + 1];
        renewal[0] = 1.;
        for t in 1..=n {
            wait[t] = survival[t - 1] - survival[t];
            assert!(wait[t] >= 0. && survival[t] >= 0.);
            renewal[t] = (1..=t).map(|j| wait[j] * renewal[t - j]).sum();
        }
        Self {
            survival,
            wait,
            renewal,
        }
    }
    fn lomax(n: usize, alpha: f64) -> Self {
        Self::new(n, |t| (1. + t as f64).powf(-alpha))
    }
    // Sum over the last event before or at age, including preparation.
    fn persistence(&self, age: usize, lag: usize) -> f64 {
        (0..=age)
            .map(|s| self.renewal[s] * self.survival[age + lag - s])
            .sum()
    }
    // E[z^N(t)], z = re + i im. Sum on the first jump. Eq. 36, with
    // the n=0 atom supplied by the survivor, no circular convolution.
    fn transform(&self, n: usize, re: f64, im: f64) -> Vec<(f64, f64)> {
        let mut y = vec![(1., 0.); n + 1];
        for t in 1..=n {
            let (mut c, mut s) = (0., 0.);
            for j in 1..=t {
                c += self.wait[j] * y[t - j].0;
                s += self.wait[j] * y[t - j].1;
            }
            y[t] = (self.survival[t] + re * c - im * s, im * c + re * s);
        }
        y
    }
    // Independent calculation using the oracle for the first jump AFTER
    // age. The process was prepared at 0, not necessarily renewed at age.
    fn aged_mode(&self, age: usize, t: usize, z: f64, fresh: &[(f64, f64)]) -> f64 {
        let mut y = self.persistence(age, t);
        for j in 1..=t {
            let first: f64 = (0..=age)
                .map(|s| self.renewal[s] * self.wait[age + j - s])
                .sum();
            y += first * z * fresh[t - j].0;
        }
        y
    }
}

// A visible wait is the sum of a geometric number of latent waits.
// v = f/2 + (f*v)/2. Compute the small tail directly as no-change survival.
fn sign_change_clock(r: &Renewal, n: usize) -> Renewal {
    let mut s = vec![1.; n + 1];
    for t in 1..=n {
        let hidden: f64 = (1..=t).map(|j| r.wait[j] * s[t - j]).sum();
        s[t] = r.survival[t] + 0.5 * hidden;
    }
    Renewal::new(n, |t| s[t])
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() > 1 || args.first().is_some_and(|s| s != "--csv") {
        eprintln!("usage: registration-clocks [--csv]");
        std::process::exit(2)
    }
    let csv = !args.is_empty();
    let r = Renewal::lomax(4352, 0.76);
    let f = r.transform(256, -1., 0.);
    let z = (-0.04_f64).exp();
    let theta = PI / 4.;
    let y = r.transform(256, z * theta.cos(), z * theta.sin());
    if csv {
        println!("lag,literal_mass,normalized_mass,redraw_fresh,flip_fresh,redraw_age256,flip_age256,real_mode,imag_mode");
    } else {
        println!("Synthetic, mu=1.76. One-bin minimum wait. Fresh sign correlation = E[z^N].");
        println!("lag    mass(M=K)  mass(I-K)  redraw      flip    redraw@256  flip@256  Re(Y)");
    }
    for t in 0..=256 {
        if !csv && ![0, 1, 2, 4, 8, 16, 32, 64, 128, 256].contains(&t) {
            continue;
        }
        let literal = r.survival[t]; // only the n=0 term carries unit mass
        let fixed = r.persistence(t, 0);
        let old = r.persistence(256, t);
        let alt = r.aged_mode(256, t, -1., &f);
        if csv {
            println!("{t},{literal:.12},{fixed:.12},{literal:.12},{:.12},{old:.12},{alt:.12},{:.12},{:.12}",f[t].0,y[t].0,y[t].1);
        } else {
            println!("{t:3}    {literal:.6}   {fixed:.6}   {literal:.6}   {:.6}   {old:.6}   {alt:.6}  {:+.6}",f[t].0,y[t].0);
        }
    }
    if csv {
        return;
    }
    let control = Renewal::lomax(4352, 1.59);
    println!("\nFair redraw. Probability of no event in (age, age + 64].");
    println!("age        mu=1.76    mu=2.59");
    for a in [0, 16, 64, 256, 1024, 4096] {
        println!(
            "{a:4}      {:.6}   {:.6}",
            r.persistence(a, 64),
            control.persistence(a, 64)
        );
    }
    let visible = sign_change_clock(&r, 256);
    let flip = visible.transform(256, -1., 0.);
    let gap = (0..=256)
        .map(|i| (r.survival[i] - flip[i].0).abs())
        .fold(0.0_f64, f64::max);
    println!("\nRedraw on latent events vs flip on visible changes. Max correlation error {gap:.2e} across 257 lags.");
    whole::report();
}

#[cfg(test)]
mod tests {
    use super::*;
    fn close(a: f64, b: f64) {
        assert!((a - b).abs() < 2e-11, "{a} vs {b}");
    }
    #[test]
    fn thinned_flip_equals_latent_redraw() {
        for a in [0.76, 1.0, 1.59, 2.5] {
            let r = Renewal::lomax(512, a);
            let visible = sign_change_clock(&r, 512);
            let alt = visible.transform(256, -1., 0.);
            for (i, &(v, _)) in alt.iter().enumerate() {
                close(v, r.survival[i]);
            }
            for t in [1, 16, 64, 256] {
                close(visible.aged_mode(256, t, -1., &alt), r.persistence(256, t));
            }
        }
    }
    #[test]
    fn one_event_every_bin() {
        let r = Renewal::new(96, |t| f64::from(t == 0));
        let y = r.transform(80, 0., 1.);
        for (i, &(a, b)) in y.iter().enumerate() {
            close(a, (PI * i as f64 / 2.).cos());
            close(b, (PI * i as f64 / 2.).sin());
        }
    }
    #[test]
    fn geometric_has_no_age_effect() {
        let r = Renewal::new(256, |t| 0.875_f64.powi(t as i32));
        for z in [-1.0_f64, 0., 0.5, 1.] {
            let f = r.transform(64, z, 0.);
            for t in [0, 1, 2, 8, 64] {
                let exact = (0.875 + 0.125 * z).powi(t as i32);
                close(f[t].0, exact);
                close(r.aged_mode(152, t, z, &f), exact);
            }
        }
    }
    #[test]
    fn mass_and_age() {
        let r = Renewal::lomax(512, 0.76);
        let unit = r.transform(256, 1., 0.);
        let redraw = r.transform(256, 0., 0.);
        for t in 0..=256 {
            close(unit[t].0, 1.);
            close(redraw[t].0, r.survival[t]);
            close(r.persistence(t, 0), 1.);
            close(r.aged_mode(256, t, 1., &unit), 1.);
        }
        assert!(r.persistence(256, 64) > r.persistence(0, 64) + 0.1);
    }
    #[test]
    fn exhaustive_count_distribution() {
        let r = Renewal::lomax(16, 0.76);
        // Enumerate renewal compositions. Compare Eq. 44 with first-step recursion.
        fn tree(r: &Renewal, t: usize, n: usize, p: f64, out: &mut [f64]) {
            out[n] += p * r.survival[t];
            for j in 1..=t {
                tree(r, t - j, n + 1, p * r.wait[j], out);
            }
        }
        let mut dist = [0.; 17];
        tree(&r, 16, 0, 1., &mut dist);
        close(dist.iter().sum(), 1.);
        for z in [-1.0_f64, 0., 0.5, 1.] {
            let moment = dist
                .iter()
                .enumerate()
                .map(|(n, p)| p * z.powi(n as i32))
                .sum();
            close(r.transform(16, z, 0.)[16].0, moment)
        }
    }
}
