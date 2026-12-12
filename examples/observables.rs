//! Synthetic measurement study. Implements the three walking rules on the
//! SAME renewal times, and compares known events with visible crossings.
use std::f64::consts::TAU;
struct Rng(u64);
impl Rng {
    fn u(&mut self) -> f64 {
        // The high 52 bits of a xorshift64* output, strictly inside (0,1).
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        let x = self.0.wrapping_mul(2685821657736338717);
        ((x >> 12) as f64 + 0.5) / (1u64 << 52) as f64
    }
    fn sign(&mut self) -> i32 {
        if self.u() < 0.5 {
            1
        } else {
            -1
        }
    }
    fn wait(&mut self, a: f64) -> usize {
        ((-self.u().ln() / a).exp_m1().ceil() as usize).max(1)
    }
}
fn slope(x: &[f64], y: &[f64]) -> f64 {
    assert_eq!(x.len(), y.len());
    let m = x.iter().sum::<f64>() / x.len() as f64;
    x.iter().zip(y).map(|(a, b)| (a - m) * b).sum::<f64>()
        / x.iter().map(|a| (a - m).powi(2)).sum::<f64>()
}
fn entropy(h: &[usize]) -> f64 {
    let total = h.iter().sum::<usize>() as f64;
    h.iter()
        .filter(|&&n| n != 0)
        .map(|&n| {
            let p = n as f64 / total;
            -p * p.ln()
        })
        .sum()
}
const WINDOWS: [usize; 6] = [16, 32, 64, 128, 256, 512];
// Displacements through t, including events exactly at t. Step signs and
// velocity signs are independent. Fresh trajectories for ensemble origins.
fn walk(rng: &mut Rng, a: f64) -> [[i32; 3]; 6] {
    let mut pos = [0; 3];
    let mut t = 0;
    let mut next = rng.wait(a);
    let mut vel = rng.sign();
    WINDOWS.map(|end| {
        while t < end {
            let until = next.min(end);
            pos[1] += vel * (until - t) as i32;
            t = until;
            if next == t {
                pos[0] += rng.sign();
                pos[2] += 1;
                vel = rng.sign();
                next = t.saturating_add(rng.wait(a));
            }
        }
        pos
    })
}
fn walkers(a: f64, n: usize) -> [f64; 3] {
    let mut rng = Rng(34863);
    let mut hist = vec![vec![vec![0; 1025]; 3]; 6];
    for _ in 0..n {
        for (row, v) in hist.iter_mut().zip(walk(&mut rng, a)) {
            for (h, x) in row.iter_mut().zip(v) {
                h[(512 + x) as usize] += 1;
            }
        }
    }
    [0, 1, 2].map(|i| {
        slope(
            &WINDOWS.map(|x| (x as f64).ln()),
            &hist.iter().map(|h| entropy(&h[i])).collect::<Vec<_>>(),
        )
    })
}
// Uniform width bands. A transition over several bands counts once here.
fn stripes(signal: &[f64], width: f64) -> Vec<f64> {
    assert!(width > 0.);
    signal
        .windows(2)
        .enumerate()
        .filter_map(|(i, v)| {
            ((v[0] / width).floor() != (v[1] / width).floor()).then_some((i + 1) as f64)
        })
        .collect()
}
// DFA1 on the cumulative demeaned signal. Equal non-overlapping blocks.
fn dfa(x: &[f64]) -> f64 {
    let avg = x.iter().sum::<f64>() / x.len() as f64;
    let profile: Vec<_> = x
        .iter()
        .scan(0., |s, v| {
            *s += v - avg;
            Some(*s)
        })
        .collect();
    let fluct = WINDOWS.map(|w| {
        let t: Vec<_> = (0..w).map(|i| i as f64).collect();
        let mut sum = 0.;
        for y in profile.chunks_exact(w) {
            let grad = slope(&t, y);
            let mid = y.iter().sum::<f64>() / w as f64;
            for i in 0..w {
                sum += (y[i] - mid - grad * (t[i] - (w - 1) as f64 / 2.)).powi(2);
            }
        }
        (sum / (x.len() / w * w) as f64).sqrt().ln()
    });
    slope(&WINDOWS.map(|x| (x as f64).ln()), &fluct)
}
// Welch, Hann taper, 50% overlap, segment demeaning. Fixed frequency range.
// The common scale factor in the periodogram does not affect log slope.
fn beta(x: &[f64]) -> f64 {
    const N: usize = 512;
    let mut logs = vec![];
    let mut bins = vec![];
    for k in 3..=48 {
        let mut p = 0.;
        let table: Vec<_> = (0..N)
            .map(|i| {
                let tap = 0.5 - 0.5 * (TAU * i as f64 / (N - 1) as f64).cos();
                let (s, c) = (TAU * (i * k) as f64 / N as f64).sin_cos();
                (tap * c, tap * s)
            })
            .collect();
        for y in x.windows(N).step_by(N / 2) {
            let m = y.iter().sum::<f64>() / N as f64;
            let (mut re, mut im) = (0., 0.);
            for (&v, &(c, s)) in y.iter().zip(&table) {
                re += (v - m) * c;
                im += (v - m) * s;
            }
            p += re * re + im * im;
        }
        logs.push(p.ln());
        bins.push((k as f64).ln());
    }
    -slope(&bins, &logs)
}
fn instrument(a: f64, seed: u64) -> (usize, usize, usize, f64, f64) {
    let mut r = Rng(seed);
    let mut x = vec![];
    let mut obs = vec![];
    let mut events = 0;
    let mut v = r.sign();
    let mut next = r.wait(a);
    for i in 0..65536 {
        if i == next {
            events += 1;
            v = r.sign();
            next = i.saturating_add(r.wait(a));
        }
        x.push(v as f64);
        obs.push(v as f64 + 0.16 * (TAU * i as f64 / 24.).sin());
    }
    (
        events,
        stripes(&x, 1.5).len(),
        stripes(&obs, 0.25).len(),
        dfa(&x),
        beta(&x),
    )
}
fn main() {
    println!("Independent fresh trajectories, 40000 per row. Entropy slopes over 16 to 512 bins.");
    println!("mu     signed steps    velocity    event count");
    for a in [0.76, 0.83, 0.86, 1.29, 1.59, 2.5] {
        let [s, v, c] = walkers(a, 40000);
        println!("{:.2}     {s:.4}         {v:.4}       {c:.4}", a + 1.);
    }
    println!(
        "Single 65536-bin realisations. Velocity with fair redraw. Fine bands add a weak carrier."
    );
    println!("mu     renewals    sign changes    fine crossings    DFA H    Welch beta");
    for a in [0.76, 0.83, 0.86, 1.29, 1.59, 2.5] {
        let (e, c, f, h, b) = instrument(a, 34863);
        println!(
            "{:.2}    {e:6}       {c:6}          {f:6}        {h:.4}   {b:.4}",
            a + 1.
        );
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn walks_respect_support() {
        let mut rng = Rng(55);
        for _ in 0..500 {
            for ([s, v, c], t) in walk(&mut rng, 0.76).into_iter().zip(WINDOWS) {
                assert!(s.abs() <= c && c <= t as i32 && v.abs() <= t as i32);
                assert_eq!((c - s) % 2, 0);
                assert_eq!((t as i32 - v) % 2, 0);
            }
        }
    }
    #[test]
    fn white_noise_calibration() {
        let mut rng = Rng(67);
        let x: Vec<_> = (0..65536).map(|_| rng.u()).collect();
        assert!((dfa(&x) - 0.5).abs() < 0.06);
        assert!(beta(&x).abs() < 0.10);
        assert_eq!(stripes(&[-0.1, 0.1, 0.2, 3.1, 0.4], 1.), [1., 3., 4.]);
    }
}
