//! Numerical half of the parallel construction for Poudel, Sailza & Grigolini (2026).
//! `std` only. Each test reads the same computed record, and the binary prints JSON.

mod physionet;

use std::process::ExitCode;

const PI: f64 = std::f64::consts::PI;

struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed | 1 }
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    fn uniform(&mut self) -> f64 {
        let x = self.next_u64() >> 11;
        (x as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    fn uniform_open(&mut self) -> f64 {
        self.uniform().clamp(1e-12, 1.0 - 1e-15)
    }

    fn gauss(&mut self) -> f64 {
        let u1 = self.uniform_open();
        let u2 = self.uniform();
        (-2.0 * u1.ln()).sqrt() * (2.0 * PI * u2).cos()
    }

    fn bit(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }
}

fn ols(xs: &[f64], ys: &[f64]) -> (f64, f64) {
    let n = xs.len() as f64;
    if n < 3.0 || xs.len() != ys.len() {
        return (f64::NAN, f64::NAN);
    }
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut sxx = 0.0;
    let mut sxy = 0.0;
    let mut syy = 0.0;
    for i in 0..xs.len() {
        let dx = xs[i] - mx;
        let dy = ys[i] - my;
        sxx += dx * dx;
        sxy += dx * dy;
        syy += dy * dy;
    }
    if sxx == 0.0 || syy == 0.0 {
        return (f64::NAN, f64::NAN);
    }
    let slope = sxy / sxx;
    let r2 = (sxy * sxy) / (sxx * syy);
    (slope, r2)
}

fn mean_std(xs: &[f64]) -> (f64, f64) {
    let n = xs.len() as f64;
    let m = xs.iter().sum::<f64>() / n;
    if xs.len() < 2 {
        return (m, 0.0);
    }
    let v = xs.iter().map(|x| (x - m).powi(2)).sum::<f64>() / (n - 1.0);
    (m, v.sqrt())
}

fn jf(x: f64) -> String {
    if x.is_finite() {
        format!("{x:.6}")
    } else {
        "null".into()
    }
}

fn ja(xs: &[f64]) -> String {
    let body = xs.iter().map(|x| jf(*x)).collect::<Vec<_>>().join(", ");
    format!("[{body}]")
}

/// Renewal event rate on an ordinary renewal process with `ψ(τ) = (μ−1) τ^{−μ}` for `τ ≥ 1`.
/// Returns `(slope of log rate vs log t, R², bins used)`.
fn renewal_slope(mu: f64, seed: u64) -> (f64, f64, usize) {
    let t_max = 2.0e4_f64;
    let n_traj = 2000usize;
    let n_bins = 12usize;
    let t_lo = 40.0_f64;
    let t_hi = 6.0e3_f64;
    let log_lo = t_lo.ln();
    let log_hi = t_hi.ln();
    let mut edges = Vec::with_capacity(n_bins + 1);
    for i in 0..=n_bins {
        edges.push((log_lo + (log_hi - log_lo) * i as f64 / n_bins as f64).exp());
    }
    let mut counts = vec![0u64; n_bins];
    let mut rng = Rng::new(seed);
    let alpha = mu - 1.0;
    for _ in 0..n_traj {
        let mut t = 0.0;
        loop {
            let tau = rng.uniform_open().powf(-1.0 / alpha);
            t += tau;
            if t >= t_max {
                break;
            }
            if t >= t_lo && t < t_hi {
                let z = (t.ln() - log_lo) / (log_hi - log_lo);
                let mut i = (z * n_bins as f64).floor() as usize;
                if i >= n_bins {
                    i = n_bins - 1;
                }
                counts[i] += 1;
            }
        }
    }
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for i in 0..n_bins {
        if counts[i] >= 40 {
            let width = edges[i + 1] - edges[i];
            let center = (edges[i] * edges[i + 1]).sqrt();
            let rate = counts[i] as f64 / (n_traj as f64 * width);
            xs.push(center.ln());
            ys.push(rate.ln());
        }
    }
    let (slope, r2) = ols(&xs, &ys);
    (slope, r2, xs.len())
}

/// Laminar lengths of `x ↦ x + x^z` on `[0, 1)` with uniform reinjection.
/// Capped iterations are kept as the cap so the survival function below the cap stays unbiased.
fn laminar_lengths(z: f64, n_events: usize, seed: u64, lmax: u64) -> (Vec<f64>, usize) {
    let mut rng = Rng::new(seed);
    let mut lengths = Vec::with_capacity(n_events);
    let mut capped = 0usize;
    while lengths.len() < n_events {
        let mut x = rng.uniform().max(1e-15);
        let mut steps = 0u64;
        loop {
            x += x.powf(z);
            steps += 1;
            if x >= 1.0 {
                lengths.push(steps as f64);
                break;
            }
            if steps >= lmax {
                lengths.push(lmax as f64);
                capped += 1;
                break;
            }
        }
    }
    (lengths, capped)
}

/// Hill estimator for `ψ(τ) ∝ τ^{−μ}`: conditional on `τ ≥ τ_min`, `μ = 1 + 1/⟨log(τ/τ_min)⟩`.
fn hill_mu(samples: &[f64], tau_min: f64) -> Option<f64> {
    let mut n = 0.0;
    let mut s = 0.0;
    for t in samples {
        if *t >= tau_min && t.is_finite() {
            s += (t / tau_min).ln();
            n += 1.0;
        }
    }
    if n < 25.0 || s <= 0.0 {
        None
    } else {
        Some(1.0 + n / s)
    }
}

fn manneville_estimate(z: f64, seed: u64) -> (f64, f64, usize) {
    let (lengths, capped) = laminar_lengths(z, 6000, seed, 400_000);
    let primary = hill_mu(&lengths, 40.0).unwrap_or(f64::NAN);
    let check = hill_mu(&lengths, 120.0).unwrap_or(f64::NAN);
    (primary, check, capped)
}

struct RotationReport {
    max_gap: i64,
    distinct_gaps: usize,
    visits: usize,
}

fn rotation_returns() -> RotationReport {
    let alpha = (5.0_f64.sqrt() - 1.0) / 2.0;
    let eps = 0.05;
    let mut x = 0.2;
    let mut last = 0i64;
    let mut max_gap = 0i64;
    let mut visits = 0usize;
    let mut gaps = Vec::new();
    for n in 1..150_000 {
        x += alpha;
        x -= x.floor();
        if x < eps {
            if visits > 0 {
                let gap = n - last;
                if gap > max_gap {
                    max_gap = gap;
                }
                gaps.push(gap);
            }
            last = n;
            visits += 1;
        }
    }
    gaps.sort_unstable();
    gaps.dedup();
    RotationReport {
        max_gap,
        distinct_gaps: gaps.len(),
        visits,
    }
}

fn return_mu_coin(seed: u64) -> f64 {
    let mut rng = Rng::new(seed);
    let mut s: i64 = 0;
    let mut last = 0usize;
    let mut rets = Vec::new();
    for n in 1..=4_000_000 {
        s += if rng.bit() { 1 } else { -1 };
        if s == 0 {
            if last > 0 {
                rets.push((n - last) as f64);
            }
            last = n;
        }
    }
    hill_mu(&rets, 16.0).unwrap_or(f64::NAN)
}

fn return_mu_gauss(seed: u64) -> f64 {
    let mut rng = Rng::new(seed);
    let mut phi = 0.0;
    let mut last = 0usize;
    let mut prev = 1.0;
    let mut rets = Vec::new();
    for n in 1..=2_000_000 {
        phi += rng.gauss();
        let sign = if phi >= 0.0 { 1.0 } else { -1.0 };
        if sign != prev {
            if last > 0 {
                rets.push((n - last) as f64);
            }
            last = n;
            prev = sign;
        }
    }
    hill_mu(&rets, 8.0).unwrap_or(f64::NAN)
}

fn event_times(z: f64, n_events: usize, seed: u64) -> Vec<f64> {
    let mut rng = Rng::new(seed);
    let mut times = Vec::with_capacity(n_events);
    let mut t = 0.0;
    while times.len() < n_events {
        let mut x = rng.uniform().max(1e-12);
        let mut steps = 0.0;
        loop {
            x += x.powf(z);
            steps += 1.0;
            if x >= 1.0 || steps > 80_000.0 {
                t += steps;
                times.push(t);
                break;
            }
        }
    }
    times
}

fn phase_at(times: &[f64], t: f64) -> f64 {
    if times.len() < 2 || t <= times[0] {
        return 0.0;
    }
    let i = match times.binary_search_by(|tt| tt.partial_cmp(&t).unwrap()) {
        Ok(i) => i,
        Err(i) => i.saturating_sub(1),
    };
    if i + 1 >= times.len() {
        return 0.0;
    }
    let frac = ((t - times[i]) / (times[i + 1] - times[i])).clamp(0.0, 1.0);
    2.0 * PI * frac
}

fn gamma_nm(a: &[f64], b: &[f64], n: f64, m: f64) -> f64 {
    let mut c = 0.0;
    let mut s = 0.0;
    let len = a.len().min(b.len());
    for i in 0..len {
        let ang = n * a[i] - m * b[i];
        c += ang.cos();
        s += ang.sin();
    }
    let k = len as f64;
    (c / k).hypot(s / k)
}

struct RenewalPair {
    mu_a: f64,
    mu_b: f64,
    gamma11: f64,
    gamma21: f64,
}

fn independent_renewal_pair(z: f64) -> RenewalPair {
    let ta = event_times(z, 2500, 11);
    let tb = event_times(z, 2500, 29);
    let da: Vec<f64> = ta.windows(2).map(|w| w[1] - w[0]).collect();
    let db: Vec<f64> = tb.windows(2).map(|w| w[1] - w[0]).collect();
    let t0 = ta[0].max(tb[0]);
    let t1 = ta[ta.len() - 2].min(tb[tb.len() - 2]);
    let n = 1200usize;
    let mut pa = Vec::with_capacity(n);
    let mut pb = Vec::with_capacity(n);
    for i in 0..n {
        let t = t0 + (t1 - t0) * (i as f64 + 0.5) / n as f64;
        pa.push(phase_at(&ta, t));
        pb.push(phase_at(&tb, t));
    }
    RenewalPair {
        mu_a: hill_mu(&da, 30.0).unwrap_or(f64::NAN),
        mu_b: hill_mu(&db, 30.0).unwrap_or(f64::NAN),
        gamma11: gamma_nm(&pa, &pb, 1.0, 1.0),
        gamma21: gamma_nm(&pa, &pb, 2.0, 1.0),
    }
}

struct DriveReport {
    gamma_12: f64,
    gamma_1_drive: f64,
    gamma_2_drive: f64,
    gamma_21: f64,
}

/// Two phase equations. `k_drive` locks each phase to the probe. `k_couple` locks
/// them to each other. The probe frequency need not equal either natural frequency.
fn two_clocks(
    omega1: f64,
    omega2: f64,
    probe_omega: f64,
    k_drive: f64,
    k_couple: f64,
    sigma: f64,
    seed: u64,
) -> DriveReport {
    let mut rng = Rng::new(seed);
    let dt = 0.01;
    let mut th1 = 0.3;
    let mut th2 = 1.1;
    let burn = 20_000usize;
    let n = 40_000usize;
    let mut a = Vec::new();
    let mut b = Vec::new();
    let mut d = Vec::new();
    for i in 0..(burn + n) {
        let t = i as f64 * dt;
        let drive = probe_omega * t;
        let g1 = rng.gauss();
        let g2 = rng.gauss();
        th1 += (omega1 - k_drive * (th1 - drive).sin() + k_couple * (th2 - th1).sin() + sigma * g1)
            * dt;
        th2 += (omega2 - k_drive * (th2 - drive).sin() + k_couple * (th1 - th2).sin() + sigma * g2)
            * dt;
        if i >= burn && (i - burn).is_multiple_of(5) {
            a.push(th1);
            b.push(th2);
            d.push(drive);
        }
    }
    DriveReport {
        gamma_12: gamma_nm(&a, &b, 1.0, 1.0),
        gamma_1_drive: gamma_nm(&a, &d, 1.0, 1.0),
        gamma_2_drive: gamma_nm(&b, &d, 1.0, 1.0),
        gamma_21: gamma_nm(&a, &b, 2.0, 1.0),
    }
}

fn adler_period(nu: f64, k: f64) -> f64 {
    let dt = 1.0e-4;
    let mut phi: f64 = 0.0;
    let mut t = 0.0;
    let target = 2.0 * PI;
    while phi < target && t < 1.0e5 {
        phi += (nu - k * phi.sin()) * dt;
        t += dt;
    }
    t
}

fn adler_rate(nu: f64, k: f64) -> f64 {
    let phi_star = (nu / k).asin();
    let amp = 0.02;
    let mut phi = phi_star + amp;
    let dt = 2.0e-4;
    let threshold = amp / std::f64::consts::E;
    let mut t = 0.0;
    while (phi - phi_star).abs() > threshold && t < 200.0 {
        phi += (nu - k * phi.sin()) * dt;
        t += dt;
    }
    1.0 / t
}

fn locked_acf_var(nu: f64, k: f64, sigma: f64, seed: u64) -> (f64, f64) {
    let mut rng = Rng::new(seed);
    let dt = 0.02;
    let mut phi = (nu / k).asin();
    let n = 30_000usize;
    let burn = 4_000usize;
    let mut xs = Vec::with_capacity(n - burn);
    for i in 0..n {
        phi += (nu - k * phi.sin()) * dt + sigma * rng.gauss() * dt.sqrt();
        if i >= burn {
            xs.push(phi);
        }
    }
    let mean = xs.iter().sum::<f64>() / xs.len() as f64;
    let mut var = 0.0;
    let mut c0 = 0.0;
    let mut c1 = 0.0;
    for i in 0..xs.len() {
        let d = xs[i] - mean;
        var += d * d;
        c0 += d * d;
        if i + 1 < xs.len() {
            c1 += d * (xs[i + 1] - mean);
        }
    }
    (c1 / c0, var / xs.len() as f64)
}

/// Uniform reinjection into the bottleneck `dx/dt = x²`, exit at 1.
/// The passage time is the integral `1/x₀ − 1`. Survival `(t+1)^{−1}` means μ = 2.
fn bottleneck_mu(seed: u64) -> f64 {
    let mut rng = Rng::new(seed);
    let mut waits = Vec::with_capacity(8000);
    for _ in 0..8000 {
        let x0 = rng.uniform().clamp(1.0e-6, 1.0 - 1.0e-9);
        waits.push(1.0 / x0 - 1.0);
    }
    hill_mu(&waits, 20.0).unwrap_or(f64::NAN)
}

fn edge_slip_mu(sigma: f64, seed: u64) -> (f64, f64, usize) {
    let k = 1.0;
    let nu = 1.0;
    let dt = 0.01;
    let mut rng = Rng::new(seed);
    let mut phi: f64 = 0.0;
    let mut last = 0.0;
    let mut waits = Vec::new();
    let steps = 2_000_000usize;
    let mut crossings = 0.0;
    for i in 0..steps {
        phi += (nu - k * phi.sin()) * dt + sigma * rng.gauss() * dt.sqrt();
        let t = (i as f64) * dt;
        while phi > 2.0 * PI * (crossings + 1.0) {
            crossings += 1.0;
            if last > 0.0 {
                waits.push(t - last);
            }
            last = t;
        }
    }
    let n = waits.len();
    let mu_body = hill_mu(&waits, 1.0).unwrap_or(f64::NAN);
    let mu_tail = if n >= 40 {
        let mut sorted = waits.clone();
        sorted.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let xmin = sorted[n / 2];
        hill_mu(&sorted, xmin).unwrap_or(f64::NAN)
    } else {
        f64::NAN
    };
    (mu_body, mu_tail, n)
}

// The scalar fields also support the numerical regression tests.
#[cfg_attr(not(test), allow(dead_code))]
struct Summary {
    json: String,
    c1_slope_155: f64,
    c1_slope_180: f64,
    c1_slope_250: f64,
    c4_mu: Vec<f64>,
    c4_spread: Vec<f64>,
    c4_z: Vec<f64>,
    c5_max_gap: i64,
    c5_distinct: usize,
    c5_coin: f64,
    c5_gauss: f64,
    c6_g11: f64,
    c6_shared_12: f64,
    c6_shared_drive: f64,
    c6_direct_12: f64,
    c6_direct_drive: f64,
    c6_free_12: f64,
    c7_period_err: f64,
    c7_rate_err: f64,
    c7_acf: Vec<f64>,
    c7_var: Vec<f64>,
    c7_slip_mu: f64,
    c7_slip_body: f64,
    c7_slip_n: usize,
    c7_bottleneck_mu: f64,
}

fn compute(phy: &str) -> Summary {
    let (s155, r155, n155) = renewal_slope(1.55, 3);
    let (s180, r180, n180) = renewal_slope(1.80, 4);
    let (s250, r250, n250) = renewal_slope(2.50, 5);

    let zs = [2.0, 2.25, 2.5, 3.0];
    let seeds = [7u64, 11, 13, 17];
    let mut mu_means = Vec::new();
    let mut mu_spreads = Vec::new();
    let mut mu_checks = Vec::new();
    let mut cap_fracs = Vec::new();
    for (iz, z) in zs.iter().enumerate() {
        let mut est = Vec::new();
        let mut chk = Vec::new();
        let mut caps = 0.0;
        for seed in seeds {
            let (p, c, cap) = manneville_estimate(*z, seed + iz as u64 * 100);
            est.push(p);
            chk.push(c);
            caps += cap as f64 / 6000.0;
        }
        let (m, sd) = mean_std(&est);
        let (mc, _) = mean_std(&chk);
        mu_means.push(m);
        mu_spreads.push(sd);
        mu_checks.push(mc);
        cap_fracs.push(caps / seeds.len() as f64);
    }

    let rot = rotation_returns();
    let coin = return_mu_coin(21);
    let gauss = return_mu_gauss(22);

    let pair = independent_renewal_pair(2.25);
    let golden = (5.0_f64.sqrt() + 1.0) / 2.0;
    let shared = two_clocks(1.0, 1.0, 1.0, 1.6, 0.0, 0.45, 31);
    let direct = two_clocks(1.0, 1.0, golden, 0.0, 1.6, 0.45, 32);
    let free = two_clocks(1.0, golden, 1.0, 0.0, 0.0, 0.05, 33);

    let nu_per = 1.4;
    let k_ad = 1.0;
    let period = adler_period(nu_per, k_ad);
    let period_th = 2.0 * PI / (nu_per * nu_per - k_ad * k_ad).sqrt();
    let nu_rel = 0.6;
    let rate = adler_rate(nu_rel, k_ad);
    let rate_th = (k_ad * k_ad - nu_rel * nu_rel).sqrt();

    let nus = [0.30, 0.55, 0.75, 0.88, 0.94];
    let mut acfs = Vec::new();
    let mut vars = Vec::new();
    for nu in nus {
        let (a, v) = locked_acf_var(nu, 1.0, 0.08, 40);
        acfs.push(a);
        vars.push(v);
    }
    let (slip_body, slip_mu, slip_n) = edge_slip_mu(0.05, 41);
    let bottle = bottleneck_mu(42);

    let z_inv = [1.84 / 0.84, 1.76 / 0.76, 1.83 / 0.83];

    let json = format!(
        r#"{{
  "paper": "Poudel, Sailza and Grigolini, Front. Netw. Physiol. 2026",
  "doi": "10.3389/fnetp.2026.1948000",
  "label": "simulations and optional Chi reanalysis. C2 and C3 use reported estimates",
  "c1_renewal_rate": {{
    "density": "psi(tau) = (mu-1) tau^(-mu) on [1, infinity), ordinary renewal",
    "mu_1_55": {{"slope": {s155}, "theory_mu_minus_2": {t155}, "r2": {r155}, "bins": {n155}}},
    "mu_1_80": {{"slope": {s180}, "theory_mu_minus_2": {t180}, "r2": {r180}, "bins": {n180}}},
    "mu_2_50_finite_mean_control": {{"slope": {s250}, "theory_note": "rate approaches a constant, so the log-log slope is near 0 rather than mu-2", "r2": {r250}, "bins": {n250}}}
  }},
  "c2_delta_mu": {{
    "naam_jap_delta": [0.83, 0.76, 0.86],
    "naam_jap_mu": [1.83, 1.76, 1.86],
    "chi_mu": [2.29, 2.59],
    "chi_delta": [{cd0}, {cd1}],
    "branch": "delta = mu-1 for mu<2; delta = 1/(mu-1) for mu>2"
  }},
  "c3_estimators_subject8_before": {{
    "mdea_delta": 0.83,
    "mdea_mu": 1.83,
    "welch_beta": 1.17,
    "welch_r2": 0.98,
    "welch_mu": 1.83,
    "survival_mu": 1.84,
    "survival_se": 0.01,
    "mu_R": 1.17,
    "dfa_H": [1.08, 1.12, 1.07],
    "two_H_minus_1": [1.16, 1.24, 1.14],
    "beta_from_mdea_mu": [1.17, 1.24, 1.14],
    "dfa_mu": [1.84, 1.76, 1.86],
    "before_beta_minus_twoHminus1": 0.01,
    "identity": "under Rule 3, mu_R = 2-delta and beta = 3-mu are the same number"
  }},
  "c4_manneville": {{
    "z": [2.0, 2.25, 2.5, 3.0],
    "mu_theory": [2.0, 1.8, 1.666667, 1.5],
    "mu_hill_tau40_mean": {mu_m},
    "mu_hill_tau40_std": {mu_s},
    "mu_hill_tau120_mean": {mu_c},
    "cap_fraction": {caps},
    "seeds": 4,
    "trials_per_seed": 6000,
    "z_from_mu": {{"1.84": {z184}, "1.76": {z176}, "1.83": {z183}}},
    "z_9_4": 2.25,
    "mu_9_5": 1.8
  }},
  "c5_clocks": {{
    "rotation_alpha": "(sqrt(5)-1)/2",
    "target_length": 0.05,
    "max_return_gap": {gap},
    "distinct_return_gaps": {dist},
    "visits": {visits},
    "coin_walk_mu": {coin},
    "phase_diffusion_mu": {gauss},
    "sparre_andersen_mu": 1.5
  }},
  "c6_locks": {{
    "independent_manneville_z": 2.25,
    "independent_mu": [{mua}, {mub}],
    "independent_gamma_1_1": {g11},
    "independent_gamma_2_1": {g21},
    "shared_drive_gamma_1_1": {s12},
    "shared_drive_gamma_vs_drive": [{s1d}, {s2d}],
    "shared_drive_gamma_2_1": {s21},
    "direct_coupling_gamma_1_1": {d12},
    "direct_coupling_gamma_vs_drive": [{d1d}, {d2d}],
    "free_clocks_gamma_1_1": {f12},
    "free_clocks_gamma_vs_drive": [{f1d}, {f2d}]
  }},
  "c7_adler": {{
    "K": 1.0,
    "period_nu": 1.4,
    "period_simulated": {per},
    "period_theory": {perth},
    "period_relative_error": {perr},
    "relaxation_nu": 0.6,
    "relaxation_rate_simulated": {rate},
    "relaxation_rate_theory": {rateth},
    "relaxation_relative_error": {rerr},
    "nu_below_edge": [0.30, 0.55, 0.75, 0.88, 0.94],
    "lag1_autocorrelation": {acf},
    "variance": {var},
    "edge_slip_mu_hill_from_1": {slipbody},
    "edge_slip_mu_hill_above_median": {slip},
    "edge_slip_count": {slipn},
    "edge_sigma": 0.05,
    "edge_note": "Euler-Maruyama phase diffusion through the Adler edge. The Hill index depends on the threshold, so this ensemble is not quoted as mu = 2.",
    "bottleneck_reinjection_mu": {bottle},
    "bottleneck_note": "Uniform reinjection into dx/dt = x^2, passage time 1/x0 - 1, Hill above 20. This is the z = 2 tangency with reinjection, and mu = 2."
  }},
  "physionet": {phy}
}}
"#,
        s155 = jf(s155),
        t155 = jf(1.55 - 2.0),
        r155 = jf(r155),
        n155 = n155,
        s180 = jf(s180),
        t180 = jf(1.80 - 2.0),
        r180 = jf(r180),
        n180 = n180,
        s250 = jf(s250),
        r250 = jf(r250),
        n250 = n250,
        cd0 = jf(1.0 / 1.29),
        cd1 = jf(1.0 / 1.59),
        mu_m = ja(&mu_means),
        mu_s = ja(&mu_spreads),
        mu_c = ja(&mu_checks),
        caps = ja(&cap_fracs),
        z184 = jf(z_inv[0]),
        z176 = jf(z_inv[1]),
        z183 = jf(z_inv[2]),
        gap = rot.max_gap,
        dist = rot.distinct_gaps,
        visits = rot.visits,
        coin = jf(coin),
        gauss = jf(gauss),
        mua = jf(pair.mu_a),
        mub = jf(pair.mu_b),
        g11 = jf(pair.gamma11),
        g21 = jf(pair.gamma21),
        s12 = jf(shared.gamma_12),
        s1d = jf(shared.gamma_1_drive),
        s2d = jf(shared.gamma_2_drive),
        s21 = jf(shared.gamma_21),
        d12 = jf(direct.gamma_12),
        d1d = jf(direct.gamma_1_drive),
        d2d = jf(direct.gamma_2_drive),
        f12 = jf(free.gamma_12),
        f1d = jf(free.gamma_1_drive),
        f2d = jf(free.gamma_2_drive),
        per = jf(period),
        perth = jf(period_th),
        perr = jf((period - period_th).abs() / period_th),
        rate = jf(rate),
        rateth = jf(rate_th),
        rerr = jf((rate - rate_th).abs() / rate_th),
        acf = ja(&acfs),
        var = ja(&vars),
        slipbody = jf(slip_body),
        slip = jf(slip_mu),
        slipn = slip_n,
        bottle = jf(bottle),
        phy = phy,
    );

    Summary {
        json,
        c1_slope_155: s155,
        c1_slope_180: s180,
        c1_slope_250: s250,
        c4_mu: mu_means,
        c4_spread: mu_spreads,
        c4_z: zs.to_vec(),
        c5_max_gap: rot.max_gap,
        c5_distinct: rot.distinct_gaps,
        c5_coin: coin,
        c5_gauss: gauss,
        c6_g11: pair.gamma11,
        c6_shared_12: shared.gamma_12,
        c6_shared_drive: shared.gamma_1_drive.min(shared.gamma_2_drive),
        c6_direct_12: direct.gamma_12,
        c6_direct_drive: direct.gamma_1_drive.max(direct.gamma_2_drive),
        c6_free_12: free.gamma_12,
        c7_period_err: (period - period_th).abs() / period_th,
        c7_rate_err: (rate - rate_th).abs() / rate_th,
        c7_acf: acfs,
        c7_var: vars,
        c7_slip_mu: slip_mu,
        c7_slip_body: slip_body,
        c7_slip_n: slip_n,
        c7_bottleneck_mu: bottle,
    }
}

fn chi_json() -> Result<String, String> {
    let fraction = match std::env::var("CHI_TAIL_FRACTION") {
        Ok(value) => value.parse::<f64>().ok().filter(|&f| 0.0 < f && f < 1.0),
        Err(std::env::VarError::NotPresent) => Some(physionet::TAIL_FRACTION),
        Err(std::env::VarError::NotUnicode(_)) => None,
    }
    .ok_or("CHI_TAIL_FRACTION must be a number strictly between 0 and 1")?;
    physionet::json_object(&physionet::data_dir(), fraction)
}

fn main() -> ExitCode {
    match chi_json() {
        Ok(phy) => {
            println!("{}", compute(&phy).json.trim_end());
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::OnceLock;

    fn summary() -> &'static Summary {
        static CELL: OnceLock<Summary> = OnceLock::new();
        CELL.get_or_init(|| compute("null"))
    }

    #[test]
    fn c1_rate_decays_as_mu_minus_2_only_below_the_boundary() {
        let s = summary();
        let e155 = (s.c1_slope_155 - (1.55 - 2.0)).abs();
        let e180 = (s.c1_slope_180 - (1.80 - 2.0)).abs();
        assert!(
            e155 < 0.08,
            "mu=1.55 slope {} theory {}",
            s.c1_slope_155,
            1.55 - 2.0
        );
        assert!(
            e180 < 0.08,
            "mu=1.80 slope {} theory {}",
            s.c1_slope_180,
            1.80 - 2.0
        );
        assert!(
            s.c1_slope_155 < s.c1_slope_180,
            "heavier tail should decay faster: {} vs {}",
            s.c1_slope_155,
            s.c1_slope_180
        );
        assert!(
            s.c1_slope_250 > -0.25,
            "finite-mean control should not follow a steep power: {}",
            s.c1_slope_250
        );
    }

    #[test]
    fn c2_delta_mu_arithmetic() {
        assert!((0.83_f64 + 1.0 - 1.83).abs() < 1e-12);
        assert!((0.76_f64 + 1.0 - 1.76).abs() < 1e-12);
        assert!((0.86_f64 + 1.0 - 1.86).abs() < 1e-12);
        let d229: f64 = 1.0 / (2.29 - 1.0);
        let d259: f64 = 1.0 / (2.59 - 1.0);
        assert!((d229 - 0.78).abs() < 0.01, "chi before delta {d229}");
        assert!((d259 - 0.63).abs() < 0.01, "chi during delta {d259}");
    }

    #[test]
    fn c3_two_h_minus_one_against_beta() {
        let h = [1.08, 1.12, 1.07];
        let beta_from_h: Vec<f64> = h.iter().map(|h| 2.0 * h - 1.0).collect();
        assert!((beta_from_h[0] - 1.16).abs() < 1e-9);
        assert!((1.17 - beta_from_h[0] - 0.01).abs() < 1e-9);
        let mu = [0.83 + 1.0, 0.76 + 1.0, 0.86 + 1.0];
        for i in 1..3 {
            let beta = 3.0 - mu[i];
            assert!(
                (beta_from_h[i] - beta).abs() < 1e-9,
                "during/after mismatch {} vs {}",
                beta_from_h[i],
                beta
            );
        }
        assert!((2.0_f64 - 0.83 - 1.17).abs() < 1e-12);
        assert!((3.0_f64 - 1.83 - 1.17).abs() < 1e-12);
    }

    #[test]
    fn c4_manneville_survival_mu() {
        let s = summary();
        let theory = [2.0, 1.8, 5.0 / 3.0, 1.5];
        for (i, &prediction) in theory.iter().enumerate() {
            assert!(
                (s.c4_mu[i] - prediction).abs() < 0.12,
                "z={} mu={} ± {} theory={}",
                s.c4_z[i],
                s.c4_mu[i],
                s.c4_spread[i],
                prediction
            );
            assert!(
                s.c4_spread[i] < 0.08,
                "spread at z={} is {}",
                s.c4_z[i],
                s.c4_spread[i]
            );
        }
        let z184 = 1.84 / 0.84;
        let z176 = 1.76 / 0.76;
        let z183 = 1.83 / 0.83;
        assert!((z184 - 2.19_f64).abs() < 0.005);
        assert!((z176 - 2.32_f64).abs() < 0.01);
        assert!((z183 - 2.20_f64).abs() < 0.01);
        assert!(z183 < 2.25 && 2.25 < z176);
    }

    #[test]
    fn c5_bounded_rotation_and_phase_diffusion_floor() {
        let s = summary();
        assert!(
            s.c5_distinct <= 3,
            "return gaps of a rotation into an interval take at most 3 values, got {}",
            s.c5_distinct
        );
        assert!(s.c5_max_gap < 80, "max gap {}", s.c5_max_gap);
        assert!((s.c5_coin - 1.5).abs() < 0.08, "coin-walk mu {}", s.c5_coin);
        assert!(
            (s.c5_gauss - 1.5).abs() < 0.12,
            "phase-diffusion mu {}",
            s.c5_gauss
        );
    }

    #[test]
    fn c6_matched_scaling_is_not_a_lock() {
        let s = summary();
        assert!(s.c6_g11 < 0.2, "independent renewal gamma_11 {}", s.c6_g11);
        assert!(
            s.c6_shared_12 > 0.9,
            "shared-drive gamma_11 {}",
            s.c6_shared_12
        );
        assert!(
            s.c6_shared_drive > 0.9,
            "shared-drive gamma vs drive {}",
            s.c6_shared_drive
        );
        assert!(
            s.c6_direct_12 > 0.9,
            "direct-coupling gamma_11 {}",
            s.c6_direct_12
        );
        assert!(
            s.c6_direct_drive < 0.2,
            "direct coupling should not lock to an incommensurate probe, gamma {}",
            s.c6_direct_drive
        );
        assert!(
            s.c6_free_12 < 0.2,
            "incommensurate free clocks gamma_11 {}",
            s.c6_free_12
        );
    }

    #[test]
    fn c7_adler_period_rate_and_slowing() {
        let s = summary();
        assert!(
            s.c7_period_err < 0.01,
            "period relative error {}",
            s.c7_period_err
        );
        assert!(
            s.c7_rate_err < 0.08,
            "relaxation relative error {}",
            s.c7_rate_err
        );
        assert!(
            s.c7_acf[4] > s.c7_acf[2] && s.c7_acf[2] > s.c7_acf[0],
            "lag-1 autocorrelation should rise toward the edge: {:?}",
            s.c7_acf
        );
        assert!(
            s.c7_var[4] > s.c7_var[3]
                && s.c7_var[3] > s.c7_var[2]
                && s.c7_var[2] > s.c7_var[1]
                && s.c7_var[1] > s.c7_var[0],
            "variance should rise toward the edge: {:?}",
            s.c7_var
        );
        assert!(
            (s.c7_bottleneck_mu - 2.0).abs() < 0.12,
            "z=2 bottleneck reinjection mu {}",
            s.c7_bottleneck_mu
        );
        assert!(
            s.c7_slip_n > 100 && s.c7_slip_body < 1.6 && s.c7_slip_mu > 2.5,
            "phase diffusion through the edge does not yield one mu: body {}, tail {}, n {}",
            s.c7_slip_body,
            s.c7_slip_mu,
            s.c7_slip_n
        );
    }

    #[test]
    fn c8_hill_and_survival_recover_a_pareto_tail() {
        let mu = 2.5;
        let alpha = mu - 1.0;
        let n = 8000usize;
        let mut rng = Rng::new(8);
        let mut waits = Vec::with_capacity(n);
        for _ in 0..n {
            waits.push(rng.uniform_open().powf(-1.0 / alpha));
        }
        let hill = physionet::hill_tail(&waits, 0.10).expect("hill");
        let surv = physionet::survival_fit(&waits, 0.10).expect("survival");
        assert!(
            (hill.mu - mu).abs() < 0.12,
            "hill {} on a Pareto with mu {}",
            hill.mu,
            mu
        );
        assert!(
            (surv.mu - mu).abs() < 0.20,
            "survival {} on a Pareto with mu {}",
            surv.mu,
            mu
        );
    }

    #[test]
    fn c8_a_dropout_does_not_join_waits() {
        let left = vec![
            physionet::Beat { t: 0.0, rr: 1.0 },
            physionet::Beat { t: 1.0, rr: 3.0 },
            physionet::Beat { t: 2.0, rr: 1.0 },
            physionet::Beat { t: 3.0, rr: 3.0 },
        ];
        let right = vec![
            physionet::Beat { t: 100.0, rr: 1.0 },
            physionet::Beat { t: 101.0, rr: 3.0 },
        ];
        let (mean, n_events, waits) = physionet::waiting_times(&[left, right]);
        assert!((mean - 2.0).abs() < 1e-12, "mean {mean}");
        assert_eq!(n_events, 4);
        assert_eq!(waits.len(), 2);
        assert!(
            waits.iter().all(|w| (*w - 1.0).abs() < 1e-12),
            "waits must stay inside a segment: {waits:?}"
        );
    }

    #[test]
    fn c8_hill_tail_counts_for_345_distinct_waits() {
        let waits: Vec<_> = (1..=345).map(f64::from).collect();
        assert_eq!(
            physionet::hill_tail(&waits, physionet::TAIL_FRACTION)
                .unwrap()
                .k,
            69
        );
        assert_eq!(physionet::hill_tail(&waits, 0.10).unwrap().k, 34);
    }

    #[test]
    #[ignore = "requires the optional PhysioNet data directory"]
    fn c8_chi_mean_crossing_rises_for_c2_and_clears_the_floor() {
        let dir = physionet::data_dir();
        assert!(
            dir.join("chi").is_dir(),
            "Set CHI_DATA to the PhysioNet data directory"
        );
        let report = physionet::load_report(&dir, physionet::TAIL_FRACTION).expect("chi records");
        let json = physionet::report_json(&report);
        let reference = include_str!("../results/baselines-chi.json");
        for id in 1..=8 {
            let key = format!("      \"C{id}\": ");
            let expected = reference
                .lines()
                .find(|line| line.starts_with(&key))
                .unwrap();
            let actual = json.lines().find(|line| line.starts_with(&key)).unwrap();
            assert_eq!(actual, expected, "20% reference for C{id}");
        }
        assert_eq!(report.subjects.len(), 8);
        assert_eq!(report.groups.chi, 16);
        assert_eq!(report.groups.other, 0);
        assert_eq!(report.hea_signal_channels, 0);
        assert_eq!(report.respiration_name_hits, 0);
        let c2 = &report.subjects[1];
        assert_eq!(c2.id, 2);
        assert_eq!(c2.pre.n_waits, 345);
        assert_eq!(c2.pre.hill.k, 69);
        let narrow = physionet::load_report(&dir, 0.10).expect("chi records at 10%");
        assert_eq!(narrow.subjects[1].pre.n_waits, 345);
        assert_eq!(narrow.subjects[1].pre.hill.k, 34);
        assert!(
            c2.med.hill.mu > c2.pre.hill.mu,
            "C2 Hill {} -> {}",
            c2.pre.hill.mu,
            c2.med.hill.mu
        );
        assert!(
            c2.med.survival.mu > c2.pre.survival.mu,
            "C2 survival {} -> {}",
            c2.pre.survival.mu,
            c2.med.survival.mu
        );
        assert!(
            c2.pre.hill.mu < 2.0 && c2.med.hill.mu > 2.0,
            "our C2 Hill straddles 2: {} -> {}",
            c2.pre.hill.mu,
            c2.med.hill.mu
        );
        let c7 = &report.subjects[6];
        assert_eq!(c7.id, 7);
        assert!(
            c7.med.hill.mu < c7.pre.hill.mu,
            "C7 Hill does not rise: {} -> {}",
            c7.pre.hill.mu,
            c7.med.hill.mu
        );
        for s in &report.subjects {
            assert!(
                s.pre.hill.mu > physionet::FLOOR_MU && s.med.hill.mu > physionet::FLOOR_MU,
                "C{} Hill {} {}",
                s.id,
                s.pre.hill.mu,
                s.med.hill.mu
            );
            assert!(
                s.pre.survival.mu > physionet::FLOOR_MU && s.med.survival.mu > physionet::FLOOR_MU,
                "C{} survival {} {}",
                s.id,
                s.pre.survival.mu,
                s.med.survival.mu
            );
        }
    }
}
