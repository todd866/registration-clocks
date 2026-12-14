//! Our re-analysis of the PhysioNet Meditation database (Peng et al. 1999),
//! version 1.0.0, https://physionet.org/content/meditation/1.0.0/,
//! Open Data Commons Attribution License v1.0, DOI 10.13026/C2B880.
//!
//! The text files are elapsed time in seconds and instantaneous heart rate in
//! beats per minute. RR_i = 60/HR_i. Header files declare zero signals, and the
//! record list has no respiration channel.
//!
//! The article uses crossings between horizontal stripes to construct events,
//! but it does not give the stripe width for Figure 11. These events are
//! therefore a threshold-crossing proxy: a crossing, in either direction, of
//! the record-mean RR. A gap above 2 s is a dropout (the Chi files jump from
//! at most 1.31 s to at least 5.23 s) and splits the record, so a wait does
//! not cross it.
//!
//! The Hill estimator uses a configurable upper fraction of the waits.
//! For ψ(τ) ∝ τ^{−μ} the survival is Ψ(τ) ∝ τ^{−(μ−1)}, so
//! μ = 1 + 1/H with H the mean log excess over the next-lower order statistic.
//! The survival fit is ordinary least squares of ln(j/n) on ln(τ) on that same
//! tail, and μ = 1 − slope.

use std::fs;
use std::path::{Path, PathBuf};

pub const TAIL_FRACTION: f64 = 0.20;
pub const MIN_TAIL_WAITS: usize = 20;
pub const GAP_SPLIT_S: f64 = 2.0;
pub const FLOOR_MU: f64 = 1.5;

#[derive(Clone, Copy)]
pub struct Beat {
    pub t: f64,
    pub rr: f64,
}

pub struct HillEst {
    pub mu: f64,
    pub k: usize,
    pub u: f64,
}

pub struct SurvEst {
    pub mu: f64,
    pub r2: f64,
}

pub struct Window {
    pub n_beats: usize,
    pub n_gaps: usize,
    pub duration_s: f64,
    pub n_events: usize,
    pub n_waits: usize,
    pub mean_rr_s: f64,
    pub hill: HillEst,
    pub survival: SurvEst,
}

pub struct Subject {
    pub id: u8,
    pub pre: Window,
    pub med: Window,
}

pub struct Groups {
    pub chi: usize,
    pub yoga: usize,
    pub normal: usize,
    pub metron: usize,
    pub ironman: usize,
    pub other: usize,
}

pub struct Report {
    tail_fraction: f64,
    pub subjects: Vec<Subject>,
    pub groups: Groups,
    pub hea_files: usize,
    pub hea_signal_channels: usize,
    pub respiration_name_hits: usize,
}

pub fn data_dir() -> PathBuf {
    std::env::var_os("CHI_DATA")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("data"))
}

pub fn jf(x: f64) -> String {
    if x.is_finite() {
        format!("{x:.6}")
    } else {
        "null".into()
    }
}

pub fn sorted_positive(samples: &[f64]) -> Vec<f64> {
    let mut xs: Vec<f64> = samples
        .iter()
        .copied()
        .filter(|w| w.is_finite() && *w > 0.0)
        .collect();
    xs.sort_by(|a, b| a.partial_cmp(b).unwrap());
    xs
}

/// Hill tail index. `frac` is the nominal upper fraction. The threshold is the
/// next order statistic below those `k` points, and only strict exceedances enter H.
pub fn hill_tail(samples: &[f64], frac: f64) -> Option<HillEst> {
    let xs = sorted_positive(samples);
    hill_sorted(&xs, frac)
}

pub fn hill_sorted(xs: &[f64], frac: f64) -> Option<HillEst> {
    let n = xs.len();
    if n < 2 || !(0.0 < frac && frac < 1.0) {
        return None;
    }
    let k = (frac * n as f64).floor() as usize;
    if k < MIN_TAIL_WAITS || n < k + 1 {
        return None;
    }
    let u = xs[n - k - 1];
    if u <= 0.0 {
        return None;
    }
    let mut s = 0.0;
    let mut used = 0usize;
    for x in xs.iter().skip(n - k) {
        if *x > u {
            s += (*x / u).ln();
            used += 1;
        }
    }
    if used < MIN_TAIL_WAITS || s <= 0.0 {
        return None;
    }
    let mu = 1.0 + used as f64 / s;
    Some(HillEst { mu, k: used, u })
}

/// Log-log survival fit on the same upper fraction. At the j-th largest wait,
/// the empirical survival is j/n.
pub fn survival_fit(samples: &[f64], frac: f64) -> Option<SurvEst> {
    let xs = sorted_positive(samples);
    survival_sorted(&xs, frac)
}

pub fn survival_sorted(xs: &[f64], frac: f64) -> Option<SurvEst> {
    let n = xs.len();
    if n < 2 || !(0.0 < frac && frac < 1.0) {
        return None;
    }
    let k = (frac * n as f64).floor() as usize;
    if k < MIN_TAIL_WAITS {
        return None;
    }
    let mut pts: Vec<(f64, f64)> = Vec::with_capacity(k);
    for j in 1..=k {
        let tau = xs[n - j];
        if tau > 0.0 {
            pts.push((tau.ln(), (j as f64 / n as f64).ln()));
        }
    }
    if pts.len() < MIN_TAIL_WAITS {
        return None;
    }
    let m = pts.len() as f64;
    let mx = pts.iter().map(|p| p.0).sum::<f64>() / m;
    let my = pts.iter().map(|p| p.1).sum::<f64>() / m;
    let mut sxx = 0.0;
    let mut sxy = 0.0;
    let mut syy = 0.0;
    for (x, y) in &pts {
        let dx = x - mx;
        let dy = y - my;
        sxx += dx * dx;
        sxy += dx * dy;
        syy += dy * dy;
    }
    if sxx == 0.0 || syy == 0.0 {
        return None;
    }
    let slope = sxy / sxx;
    let r2 = (sxy * sxy) / (sxx * syy);
    Some(SurvEst {
        mu: 1.0 - slope,
        r2,
    })
}

pub fn mean_rr(segments: &[Vec<Beat>]) -> f64 {
    let n_beats = segments.iter().map(|s| s.len()).sum::<usize>();
    segments
        .iter()
        .flat_map(|s| s.iter())
        .map(|b| b.rr)
        .sum::<f64>()
        / n_beats as f64
}

pub fn crosses_threshold(a: f64, b: f64, threshold: f64, upward_only: bool) -> bool {
    (a <= threshold && b > threshold) || (!upward_only && a > threshold && b <= threshold)
}

/// Mean-crossing waits. Segments are already split at dropouts.
pub fn waiting_times(segments: &[Vec<Beat>]) -> (f64, usize, Vec<f64>) {
    let mean = mean_rr(segments);
    let (n_events, waits) = crossing_waits(segments, |a, b| crosses_threshold(a, b, mean, false));
    (mean, n_events, waits.into_iter().flatten().collect())
}

/// Keep waits grouped by uninterrupted recording segment.
pub fn crossing_waits(
    segments: &[Vec<Beat>],
    is_event: impl Fn(f64, f64) -> bool,
) -> (usize, Vec<Vec<f64>>) {
    let mut n_events = 0usize;
    let mut waits = Vec::with_capacity(segments.len());
    for seg in segments {
        let events: Vec<_> = seg
            .windows(2)
            .filter(|pair| is_event(pair[0].rr, pair[1].rr))
            .map(|pair| pair[1].t)
            .collect();
        n_events += events.len();
        waits.push(
            events
                .windows(2)
                .map(|w| w[1] - w[0])
                .filter(|dt| *dt > 0.0)
                .collect(),
        );
    }
    (n_events, waits)
}

pub fn read_record(path: &Path) -> Result<(Vec<Vec<Beat>>, usize, f64), String> {
    let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut segments: Vec<Vec<Beat>> = Vec::new();
    let mut cur: Vec<Beat> = Vec::new();
    let mut prev_t: Option<f64> = None;
    let mut n_gaps = 0usize;
    let mut t0 = f64::NAN;
    let mut t1 = f64::NAN;
    for (lineno, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let mut parts = line.split_whitespace();
        let ts = parts
            .next()
            .ok_or_else(|| format!("{}:{}: missing time", path.display(), lineno + 1))?;
        let hs = parts
            .next()
            .ok_or_else(|| format!("{}:{}: missing heart rate", path.display(), lineno + 1))?;
        let t: f64 = ts
            .parse()
            .map_err(|_| format!("{}:{}: bad time", path.display(), lineno + 1))?;
        let hr: f64 = hs
            .parse()
            .map_err(|_| format!("{}:{}: bad heart rate", path.display(), lineno + 1))?;
        if !t.is_finite() || !hr.is_finite() || hr <= 0.0 {
            return Err(format!(
                "{}:{}: non-positive heart rate",
                path.display(),
                lineno + 1
            ));
        }
        if t0.is_nan() {
            t0 = t;
        }
        t1 = t;
        if let Some(p) = prev_t {
            if t - p > GAP_SPLIT_S {
                n_gaps += 1;
                if !cur.is_empty() {
                    segments.push(std::mem::take(&mut cur));
                }
            }
        }
        cur.push(Beat { t, rr: 60.0 / hr });
        prev_t = Some(t);
    }
    if !cur.is_empty() {
        segments.push(cur);
    }
    if segments.is_empty() {
        return Err(format!("{}: no beats", path.display()));
    }
    Ok((segments, n_gaps, t1 - t0))
}

fn window_from_file(path: &Path, tail_fraction: f64) -> Result<Window, String> {
    let (segments, n_gaps, duration_s) = read_record(path)?;
    let n_beats = segments.iter().map(|s| s.len()).sum();
    let (mean_rr_s, n_events, waits) = waiting_times(&segments);
    let hill = hill_tail(&waits, tail_fraction).ok_or_else(|| {
        format!(
            "{}: Hill tail too short ({} waits)",
            path.display(),
            waits.len()
        )
    })?;
    let survival = survival_fit(&waits, tail_fraction).ok_or_else(|| {
        format!(
            "{}: survival fit too short ({} waits)",
            path.display(),
            waits.len()
        )
    })?;
    Ok(Window {
        n_beats,
        n_gaps,
        duration_s,
        n_events,
        n_waits: waits.len(),
        mean_rr_s,
        hill,
        survival,
    })
}

fn count_groups(records: &Path) -> Result<Groups, String> {
    let text = fs::read_to_string(records).map_err(|e| format!("{}: {e}", records.display()))?;
    let mut g = Groups {
        chi: 0,
        yoga: 0,
        normal: 0,
        metron: 0,
        ironman: 0,
        other: 0,
    };
    for raw in text.lines() {
        let name = raw.trim();
        if name.is_empty() {
            continue;
        }
        match name.as_bytes()[0] {
            b'C' => g.chi += 1,
            b'Y' => g.yoga += 1,
            b'N' => g.normal += 1,
            b'M' => g.metron += 1,
            b'I' => g.ironman += 1,
            _ => g.other += 1,
        }
    }
    Ok(g)
}

fn hea_channels(dir: &Path) -> Result<(usize, usize), String> {
    let mut files = 0usize;
    let mut channels = 0usize;
    for ent in fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let ent = ent.map_err(|e| e.to_string())?;
        let path = ent.path();
        if path.extension().and_then(|s| s.to_str()) != Some("hea") {
            continue;
        }
        let text = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let line = text.lines().next().unwrap_or("").trim();
        let mut parts = line.split_whitespace();
        let _name = parts.next();
        let nsig: usize = parts
            .next()
            .ok_or_else(|| format!("{}: short header", path.display()))?
            .parse()
            .map_err(|_| format!("{}: bad nsig", path.display()))?;
        files += 1;
        channels += nsig;
    }
    Ok((files, channels))
}

fn respiration_name_hits(dir: &Path) -> Result<usize, String> {
    let mut hits = 0usize;
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for ent in fs::read_dir(&d).map_err(|e| format!("{}: {e}", d.display()))? {
            let ent = ent.map_err(|e| e.to_string())?;
            let path = ent.path();
            if path.is_dir() {
                stack.push(path);
                continue;
            }
            let name = ent.file_name().to_string_lossy().to_ascii_lowercase();
            if name.contains("resp")
                || name.contains("breath")
                || name.contains("flow")
                || name.contains("thor")
                || name.contains("nasal")
                || name.contains("abd")
            {
                hits += 1;
            }
        }
    }
    Ok(hits)
}

pub fn load_report(dir: &Path, tail_fraction: f64) -> Result<Report, String> {
    let mut subjects = Vec::with_capacity(8);
    for id in 1..=8 {
        let pre = window_from_file(&dir.join("chi").join(format!("C{id}.pre")), tail_fraction)?;
        let med = window_from_file(&dir.join("chi").join(format!("C{id}.med")), tail_fraction)?;
        subjects.push(Subject { id, pre, med });
    }
    let groups = count_groups(&dir.join("RECORDS"))?;
    let (hea_files, hea_signal_channels) = hea_channels(dir)?;
    let respiration_name_hits = respiration_name_hits(dir)?;
    Ok(Report {
        tail_fraction,
        subjects,
        groups,
        hea_files,
        hea_signal_channels,
        respiration_name_hits,
    })
}

fn window_json(w: &Window) -> String {
    format!(
        r#"{{"n_beats": {n_beats}, "n_gaps_above_2s": {n_gaps}, "duration_s": {dur}, "mean_rr_s": {mean}, "n_events": {nev}, "n_waits": {nw}, "hill_mu": {hill}, "hill_k": {hk}, "hill_u_s": {hu}, "survival_mu": {surv}, "survival_r2": {r2}, "above_floor_1_5": {floor}}}"#,
        n_beats = w.n_beats,
        n_gaps = w.n_gaps,
        dur = jf(w.duration_s),
        mean = jf(w.mean_rr_s),
        nev = w.n_events,
        nw = w.n_waits,
        hill = jf(w.hill.mu),
        hk = w.hill.k,
        hu = jf(w.hill.u),
        surv = jf(w.survival.mu),
        r2 = jf(w.survival.r2),
        floor = if w.hill.mu > FLOOR_MU && w.survival.mu > FLOOR_MU {
            "true"
        } else {
            "false"
        },
    )
}

pub fn json_object(dir: &Path, tail_fraction: f64) -> Result<String, String> {
    if !dir.join("chi").is_dir() {
        return Ok(format!(
            r#"{{
    "status": "not_run",
    "label": "our re-analysis",
    "estimators": {{"hill_tail_fraction": {tail_fraction}}},
    "reason": "No optional Chi files supplied. See docs/methods.md"
  }}"#
        ));
    }
    let report = load_report(dir, tail_fraction)?;
    Ok(report_json(&report))
}

pub fn report_json(report: &Report) -> String {
    let tail_fraction = report.tail_fraction;
    let mut subjects = String::new();
    let mut n_hill_rise = 0usize;
    let mut n_surv_rise = 0usize;
    let mut all_above = true;
    for (i, s) in report.subjects.iter().enumerate() {
        if i > 0 {
            subjects.push_str(",\n");
        }
        let hill_rises = s.med.hill.mu > s.pre.hill.mu;
        let surv_rises = s.med.survival.mu > s.pre.survival.mu;
        if hill_rises {
            n_hill_rise += 1;
        }
        if surv_rises {
            n_surv_rise += 1;
        }
        if !(s.pre.hill.mu > FLOOR_MU
            && s.med.hill.mu > FLOOR_MU
            && s.pre.survival.mu > FLOOR_MU
            && s.med.survival.mu > FLOOR_MU)
        {
            all_above = false;
        }
        subjects.push_str(&format!(
            r#"      "C{id}": {{"pre": {pre}, "med": {med}, "hill_rises": {hr}, "survival_rises": {sr}, "hill_delta": {hd}, "survival_delta": {sd}}}"#,
            id = s.id,
            pre = window_json(&s.pre),
            med = window_json(&s.med),
            hr = if hill_rises { "true" } else { "false" },
            sr = if surv_rises { "true" } else { "false" },
            hd = jf(s.med.hill.mu - s.pre.hill.mu),
            sd = jf(s.med.survival.mu - s.pre.survival.mu),
        ));
    }
    let c2 = &report.subjects[1];
    format!(
        r#"{{
    "status": "ran",
    "label": "our re-analysis",
    "source": {{
      "title": "Heart Rate Oscillations during Meditation",
      "version": "1.0.0",
      "url": "https://physionet.org/content/meditation/1.0.0/",
      "doi": "10.13026/C2B880",
      "licence": "Open Data Commons Attribution License v1.0",
      "citation": "Peng, Mietus, Liu, Khalsa, Douglas, Benson and Goldberger, Int. J. Cardiol. 70:101-107 (1999), doi:10.1016/S0167-5273(99)00066-2"
    }},
    "series": {{
      "signal": "elapsed time (s) and instantaneous heart rate (beats/min); RR = 60/HR",
      "chi": {chi},
      "yoga": {yoga},
      "normal_sleep": {normal},
      "metronomic_breathing_protocol": {metron},
      "ironman_sleep": {ironman},
      "other_records": {other},
      "hea_files": {hea_files},
      "hea_signal_channels": {hea_ch},
      "respiration_name_hits": {resp},
      "respiration_recorded": false,
      "respiration_note": "No respiration waveform or respiratory-interval series is in the database. The metronomic records are heart rate during paced breathing at 0.25 Hz; the rate is a protocol, not a channel. gamma_n,m was not computed. No respiratory-sinus-arrhythmia proxy was taken from the RR series."
    }},
    "event_definition": "Threshold-crossing proxy, our re-analysis. Stripe width s is not given for Figure 11, so events are crossings of the record-mean RR in either direction. Waits are elapsed annotated seconds and do not cross a gap above 2 s. Not the paper's unpublished stripe set.",
    "estimators": {{
      "hill_tail_fraction": {tail_fraction},
      "hill": "mu = 1 + 1/H, H = mean ln(tau/u) over strict exceedances of u, the next-lower order statistic",
      "survival": "OLS of ln(j/n) on ln(tau) for the same upper fraction; mu = 1 - slope"
    }},
    "floor_mu": 1.5,
    "paper_c2_mu": [2.29, 2.59],
    "subjects": {{
{subjects}
    }},
    "c2": {{
      "hill_pre": {c2hp},
      "hill_med": {c2hm},
      "survival_pre": {c2sp},
      "survival_med": {c2sm},
      "hill_rises": {c2hr},
      "survival_rises": {c2sr},
      "paper_pre": 2.29,
      "paper_med": 2.59,
      "values_match_paper": false,
      "note": "The paper's estimates use a different event definition."
    }},
    "n_subjects": 8,
    "n_hill_rise": {nhr},
    "n_survival_rise": {nsr},
    "all_above_floor_1_5": {above},
    "gamma_nm": null,
    "gamma_reason": "no respiration channel in the public records"
  }}"#,
        chi = report.groups.chi,
        yoga = report.groups.yoga,
        normal = report.groups.normal,
        metron = report.groups.metron,
        ironman = report.groups.ironman,
        other = report.groups.other,
        hea_files = report.hea_files,
        hea_ch = report.hea_signal_channels,
        resp = report.respiration_name_hits,
        subjects = subjects,
        c2hp = jf(c2.pre.hill.mu),
        c2hm = jf(c2.med.hill.mu),
        c2sp = jf(c2.pre.survival.mu),
        c2sm = jf(c2.med.survival.mu),
        c2hr = if c2.med.hill.mu > c2.pre.hill.mu {
            "true"
        } else {
            "false"
        },
        c2sr = if c2.med.survival.mu > c2.pre.survival.mu {
            "true"
        } else {
            "false"
        },
        nhr = n_hill_rise,
        nsr = n_surv_rise,
        above = if all_above { "true" } else { "false" },
    )
}
