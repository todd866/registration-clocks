//! Event-definition and tail sensitivity for the public Chi recordings.

#[allow(dead_code)]
#[path = "../physionet.rs"]
mod physionet;

use physionet::{
    crosses_threshold, crossing_waits, data_dir, hill_sorted, jf, mean_rr, read_record,
    sorted_positive, survival_sorted, Beat, HillEst, MIN_TAIL_WAITS, TAIL_FRACTION,
};
use std::fmt::Write as _;
use std::path::Path;
use std::process::ExitCode;

const FRACTIONS: [u32; 7] = [5, 10, 15, 20, 25, 30, 40];
const BOOTSTRAP_FRACTIONS: [u32; 2] = [10, 20];
const BLOCK_LEN: usize = 20;
const REPLICATES: usize = 1000;
const SEED: u64 = 20261215;

#[derive(Clone, Copy)]
enum Event {
    Mean,
    Median,
    UpwardMean,
    PreMean,
    PooledMean,
    Stripe(u32),
}

const EVENTS: [Event; 8] = [
    Event::Mean,
    Event::Median,
    Event::UpwardMean,
    Event::PreMean,
    Event::PooledMean,
    Event::Stripe(20),
    Event::Stripe(50),
    Event::Stripe(100),
];

impl Event {
    fn name(self) -> String {
        match self {
            Self::Mean => "record_mean".into(),
            Self::Median => "record_median".into(),
            Self::UpwardMean => "upward_record_mean".into(),
            Self::PreMean => "fixed_pre_mean".into(),
            Self::PooledMean => "pooled_mean".into(),
            Self::Stripe(ms) => format!("stripe_{ms}_ms"),
        }
    }

    fn waits(
        self,
        segments: &[Vec<Beat>],
        pre_mean: f64,
        pooled_mean: f64,
    ) -> (usize, Vec<Vec<f64>>) {
        let threshold = match self {
            Self::Stripe(ms) => {
                let stripe = |rr: f64| (rr * 1000.0 / f64::from(ms)).floor();
                return crossing_waits(segments, |a, b| stripe(a) != stripe(b));
            }
            Self::Mean | Self::UpwardMean => mean_rr(segments),
            Self::Median => {
                let mut rr: Vec<_> = segments.iter().flatten().map(|beat| beat.rr).collect();
                rr.sort_by(f64::total_cmp);
                (rr[(rr.len() - 1) / 2] + rr[rr.len() / 2]) / 2.0
            }
            Self::PreMean => pre_mean,
            Self::PooledMean => pooled_mean,
        };
        let upward_only = matches!(self, Self::UpwardMean);
        crossing_waits(segments, |a, b| {
            crosses_threshold(a, b, threshold, upward_only)
        })
    }
}

struct RecordingPair {
    id: u8,
    pre: Vec<Vec<Beat>>,
    med: Vec<Vec<Beat>>,
}

fn load_pairs(dir: &Path) -> Result<Vec<RecordingPair>, String> {
    (1..=8)
        .map(|id| {
            let (pre, _, _) = read_record(&dir.join("chi").join(format!("C{id}.pre")))?;
            let (med, _, _) = read_record(&dir.join("chi").join(format!("C{id}.med")))?;
            Ok(RecordingPair { id, pre, med })
        })
        .collect()
}

fn fraction(percent: u32) -> f64 {
    f64::from(percent) / 100.0
}

fn model_comparison(xs: &[f64], hill: &HillEst) -> String {
    let tail = &xs[xs.len() - hill.k..];
    let n = hill.k as f64;
    let alpha = hill.mu - 1.0;
    let u = hill.u;
    let log_ratios: f64 = tail.iter().map(|x| (x / u).ln()).sum();
    let excess: f64 = tail.iter().map(|x| x - u).sum();
    let rate = n / excess;
    let pareto_ll = n * (alpha.ln() - u.ln()) - (alpha + 1.0) * log_ratios;
    let exponential_ll = n * rate.ln() - rate * excess;
    let pareto_aic = 2.0 - 2.0 * pareto_ll;
    let exponential_aic = 2.0 - 2.0 * exponential_ll;
    let span = (tail[tail.len() - 1] / u).log10();
    format!(
        r#""pareto_aic": {}, "exponential_aic": {}, "exponential_minus_pareto_aic": {}, "tail_span_decades": {}"#,
        jf(pareto_aic),
        jf(exponential_aic),
        jf(exponential_aic - pareto_aic),
        jf(span),
    )
}

struct TailCell {
    json: String,
    hill_mu: Option<f64>,
    survival_mu: Option<f64>,
}

fn tail_cell(n_events: usize, xs: &[f64], frac: f64) -> TailCell {
    let n = xs.len();
    let k = (frac * n as f64).floor() as usize;
    let threshold = n.checked_sub(k + 1).map(|i| xs[i]);
    let strict = threshold.map_or(0, |u| n - xs.partition_point(|x| *x <= u));
    let hill = hill_sorted(xs, frac);
    let survival = survival_sorted(xs, frac);
    let hill_mu = hill.as_ref().map(|fit| fit.mu);
    let survival_mu = survival.as_ref().map(|fit| fit.mu);
    let mut json = format!(
        r#"{{"n_events": {n_events}, "n_waits": {n}, "hill_k": {strict}, "hill_u_s": {}, "hill_mu": {}, "survival_k": {k}, "survival_mu": {}, "survival_r2": {}"#,
        jf(threshold.unwrap_or(f64::NAN)),
        jf(hill_mu.unwrap_or(f64::NAN)),
        jf(survival_mu.unwrap_or(f64::NAN)),
        jf(survival.as_ref().map_or(f64::NAN, |fit| fit.r2)),
    );
    for (name, skipped, count) in [
        ("hill", hill.is_none(), strict),
        ("survival", survival.is_none(), k),
    ] {
        if skipped {
            let reason = if count < MIN_TAIL_WAITS {
                "fewer_than_20_tail_waits"
            } else {
                "degenerate_tail"
            };
            write!(json, r#", "{name}_skip": "{reason}""#).unwrap();
        }
    }
    if frac == TAIL_FRACTION {
        match hill {
            Some(hill) => write!(json, ", {}", model_comparison(xs, &hill)).unwrap(),
            None => json.push_str(r#", "model_comparison": null"#),
        }
    }
    json.push('}');
    TailCell {
        json,
        hill_mu,
        survival_mu,
    }
}

struct Rng(u64);

impl Rng {
    /// SplitMix64, with rejection to draw a uniform block index.
    fn index(&mut self, count: usize) -> usize {
        let count = count as u64;
        loop {
            self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut bits = self.0;
            bits = (bits ^ (bits >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            bits = (bits ^ (bits >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            bits ^= bits >> 31;
            if bits >= count.wrapping_neg() % count {
                return (bits % count) as usize;
            }
        }
    }
}

struct BlockSampler<'a> {
    blocks: Vec<&'a [f64]>,
    n_waits: usize,
    eligible_waits: usize,
}

impl<'a> BlockSampler<'a> {
    fn new(segments: &'a [Vec<f64>]) -> Self {
        Self {
            blocks: segments
                .iter()
                .flat_map(|waits| waits.windows(BLOCK_LEN))
                .collect(),
            n_waits: segments.iter().map(Vec::len).sum(),
            eligible_waits: segments
                .iter()
                .map(Vec::len)
                .filter(|&len| len >= BLOCK_LEN)
                .sum(),
        }
    }

    fn sample(&self, rng: &mut Rng, output: &mut Vec<f64>) {
        output.clear();
        if self.blocks.is_empty() {
            return;
        }
        while output.len() < self.n_waits {
            let block = self.blocks[rng.index(self.blocks.len())];
            let n = (self.n_waits - output.len()).min(BLOCK_LEN);
            output.extend_from_slice(&block[..n]);
        }
        output.sort_by(f64::total_cmp);
    }
}

#[derive(Default)]
struct Intervals {
    pre: Vec<f64>,
    med: Vec<f64>,
    change: Vec<f64>,
}

impl Intervals {
    fn add(&mut self, pre: Option<f64>, med: Option<f64>) {
        self.pre.extend(pre);
        self.med.extend(med);
        if let (Some(pre), Some(med)) = (pre, med) {
            self.change.push(med - pre);
        }
    }

    fn json(mut self) -> String {
        format!(
            r#"{{"pre": {}, "med": {}, "change": {}}}"#,
            interval_json(&mut self.pre),
            interval_json(&mut self.med),
            interval_json(&mut self.change),
        )
    }
}

fn interval_json(values: &mut [f64]) -> String {
    if values.is_empty() {
        return r#"{"valid_replicates": 0, "interval": null}"#.into();
    }
    values.sort_by(f64::total_cmp);
    let quantile = |p: f64| {
        let rank = p * (values.len() - 1) as f64;
        let lo = rank.floor() as usize;
        let hi = rank.ceil() as usize;
        values[lo] + (rank - lo as f64) * (values[hi] - values[lo])
    };
    format!(
        r#"{{"valid_replicates": {}, "interval": [{}, {}]}}"#,
        values.len(),
        jf(quantile(0.025)),
        jf(quantile(0.975)),
    )
}

fn bootstrap(id: u8, pre: &[Vec<f64>], med: &[Vec<f64>], rng: &mut Rng) -> Vec<String> {
    let pre = BlockSampler::new(pre);
    let med = BlockSampler::new(med);
    let mut estimates = BOOTSTRAP_FRACTIONS.map(|_| (Intervals::default(), Intervals::default()));
    let mut x = Vec::with_capacity(pre.n_waits);
    let mut y = Vec::with_capacity(med.n_waits);
    for _ in 0..REPLICATES {
        pre.sample(rng, &mut x);
        med.sample(rng, &mut y);
        for (percent, (hill, survival)) in BOOTSTRAP_FRACTIONS.into_iter().zip(&mut estimates) {
            let frac = fraction(percent);
            hill.add(
                hill_sorted(&x, frac).map(|fit| fit.mu),
                hill_sorted(&y, frac).map(|fit| fit.mu),
            );
            survival.add(
                survival_sorted(&x, frac).map(|fit| fit.mu),
                survival_sorted(&y, frac).map(|fit| fit.mu),
            );
        }
    }
    BOOTSTRAP_FRACTIONS
        .into_iter()
        .zip(estimates)
        .map(|(percent, (hill, survival))| {
            format!(
                r#"    {{"participant": "C{id}", "tail_percent": {percent}, "pre_block_eligible_waits": {}, "med_block_eligible_waits": {}, "hill": {}, "survival": {}}}"#,
                pre.eligible_waits,
                med.eligible_waits,
                hill.json(),
                survival.json(),
            )
        })
        .collect()
}

fn sweep(pairs: &[RecordingPair]) -> String {
    let mut rng = Rng(SEED);
    let mut cells = Vec::new();
    let mut intervals = Vec::new();
    for RecordingPair { id, pre, med } in pairs {
        let pre_mean = mean_rr(pre);
        let med_mean = mean_rr(med);
        let n_pre = pre.iter().map(Vec::len).sum::<usize>() as f64;
        let n_med = med.iter().map(Vec::len).sum::<usize>() as f64;
        let pooled_mean = (n_pre * pre_mean + n_med * med_mean) / (n_pre + n_med);
        for event in EVENTS {
            let name = event.name();
            let (pre_events, pre_waits) = event.waits(pre, pre_mean, pooled_mean);
            let (med_events, med_waits) = event.waits(med, pre_mean, pooled_mean);
            if matches!(event, Event::Mean) {
                intervals.extend(bootstrap(*id, &pre_waits, &med_waits, &mut rng));
            }
            let pre = sorted_positive(&pre_waits.into_iter().flatten().collect::<Vec<_>>());
            let med = sorted_positive(&med_waits.into_iter().flatten().collect::<Vec<_>>());
            for percent in FRACTIONS {
                let frac = fraction(percent);
                let pre = tail_cell(pre_events, &pre, frac);
                let med = tail_cell(med_events, &med, frac);
                let change =
                    |a: Option<f64>, b: Option<f64>| jf(a.zip(b).map_or(f64::NAN, |(a, b)| b - a));
                cells.push(format!(
                    r#"    {{"participant": "C{id}", "event": "{name}", "tail_percent": {percent}, "hill_delta": {}, "survival_delta": {}, "pre": {}, "med": {}}}"#,
                    change(pre.hill_mu, med.hill_mu),
                    change(pre.survival_mu, med.survival_mu),
                    pre.json,
                    med.json,
                ));
            }
        }
    }
    format!(
        "{{\n  \"cells\": [\n{}\n  ],\n  \"bootstrap\": {{\n    \"event\": \"record_mean\", \"block_waits\": {BLOCK_LEN}, \"replicates\": {REPLICATES}, \"seed\": {SEED}, \"level\": 0.95,\n    \"intervals\": [\n{}\n    ]\n  }}\n}}\n",
        cells.join(",\n"),
        intervals.join(",\n"),
    )
}

fn main() -> ExitCode {
    match load_pairs(&data_dir()) {
        Ok(pairs) => {
            print!("{}", sweep(&pairs));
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

    #[test]
    fn sweep_is_deterministic() {
        fn fixture(offset: usize) -> Vec<Vec<Beat>> {
            (0..2)
                .map(|segment| {
                    let mut t = 1000.0 * f64::from(segment);
                    (0..400)
                        .map(|i| {
                            t += 0.6 + ((i * 13 + offset) % 23) as f64 / 100.0;
                            let rr = 0.65 + ((i * 17 + offset) % 43) as f64 / 200.0;
                            Beat { t, rr }
                        })
                        .collect()
                })
                .collect()
        }

        let pairs = [RecordingPair {
            id: 1,
            pre: fixture(0),
            med: fixture(3),
        }];
        let a = sweep(&pairs);
        assert!(a.contains(r#""valid_replicates": 1000, "interval": ["#));
        assert_eq!(a, sweep(&pairs));
    }

    #[test]
    #[ignore = "requires the optional PhysioNet data directory"]
    fn mean_crossing_at_twenty_percent_matches_archive() {
        fn window<'a>(line: &'a str, key: &str) -> &'a str {
            line.split_once(key).unwrap().1.split_once('}').unwrap().0
        }

        fn field<'a>(window: &'a str, key: &str) -> &'a str {
            window
                .split_once(&format!("\"{key}\": "))
                .unwrap()
                .1
                .split([',', '}'])
                .next()
                .unwrap()
        }

        let reference = include_str!("../../results/baselines-chi.json");
        let output = sweep(&load_pairs(&data_dir()).unwrap());
        for id in 1..=8 {
            let key = format!("      \"C{id}\": ");
            let expected = reference
                .lines()
                .find(|line| line.starts_with(&key))
                .unwrap();
            let key = format!(
                r#"    {{"participant": "C{id}", "event": "record_mean", "tail_percent": 20,"#
            );
            let actual = output.lines().find(|line| line.starts_with(&key)).unwrap();
            for key in ["hill_delta", "survival_delta"] {
                assert_eq!(field(actual, key), field(expected, key), "C{id} {key}");
            }
            for window_key in ["\"pre\": {", "\"med\": {"] {
                for key in [
                    "n_events",
                    "n_waits",
                    "hill_k",
                    "hill_u_s",
                    "hill_mu",
                    "survival_mu",
                    "survival_r2",
                ] {
                    assert_eq!(
                        field(window(actual, window_key), key),
                        field(window(expected, window_key), key),
                        "C{id} {window_key} {key}",
                    );
                }
            }
        }
    }
}
