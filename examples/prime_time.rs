//! Exact period enumeration with floating point signal amplitudes.
const PRIMES: [u64; 8] = [2, 3, 5, 7, 11, 13, 17, 19];

fn cycle(periods: &[u64], length: u64) -> (f64, f64, f64, f64) {
    let roots: Vec<_> = periods.iter().map(|&p| ((p - 1) as f64).sqrt()).collect();
    let (mut total, mut energy, mut peak, mut minimum) = (0., 0., f64::NEG_INFINITY, f64::INFINITY);
    for t in 1..=length {
        let a = periods
            .iter()
            .zip(&roots)
            .map(|(&p, &r)| if t.is_multiple_of(p) { r } else { -1. / r })
            .sum::<f64>()
            / periods.len() as f64;
        total += a;
        energy += a * a;
        peak = peak.max(a);
        minimum = minimum.min(1. + a / 2.);
    }
    (total / length as f64, energy / length as f64, peak, minimum)
}

// Each active level p^j contributes a factor p.
fn levels(mut n: u64) -> Vec<(u64, u64)> {
    assert!(n > 0);
    let mut active = vec![];
    let mut p = 2;
    while p <= n / p {
        let mut level = 1;
        while n.is_multiple_of(p) {
            level *= p;
            active.push((level, p));
            n /= p;
        }
        p += 1;
    }
    if n > 1 {
        active.push((n, n));
    }
    active
}

fn main() {
    println!("N period mean_A mean_A_squared peak_A min_rate");
    for n in 1..=PRIMES.len() {
        let ps = &PRIMES[..n];
        let length = ps.iter().product();
        let (m, v, h, l) = cycle(ps, length);
        println!("{n} {length} {m:.10} {v:.10} {h:.10} {l:.10}");
    }
    println!(
        "Repeated period 2, eight copies, mean square {:.3}",
        cycle(&[2; 8], 2).1
    );
    println!("tick active_periods radical reconstructed");
    for n in [1, 12, 18, 64, 72, 210] {
        let hits = levels(n);
        let rad = hits
            .iter()
            .filter(|(k, p)| k == p)
            .map(|x| x.1)
            .product::<u64>();
        let full = hits.iter().map(|x| x.1).product::<u64>();
        println!(
            "{n} {:?} {rad} {full}",
            hits.iter().map(|x| x.0).collect::<Vec<_>>()
        );
    }
    println!("max_period tick indistinguishable_tick");
    let mut lcm = 1u64;
    for k in 2..=20 {
        if !lcm.is_multiple_of(k) {
            lcm *= (2..=k).find(|i| (lcm * i).is_multiple_of(k)).unwrap();
        }
        if k % 4 == 0 {
            println!("{k} 12 {}", 12 + lcm);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn recover_all_ticks() {
        for n in 1..=10000 {
            let hits = levels(n);
            assert!(hits.iter().all(|(k, _)| n % k == 0));
            assert_eq!(hits.iter().map(|x| x.1).product::<u64>(), n);
        }
    }
    #[test]
    fn concentration_and_alignment() {
        for n in 1..=7 {
            let ps = &PRIMES[..n];
            let (m, v, h, l) = cycle(ps, ps.iter().product());
            assert!(m.abs() < 1e-10 && (v - 1. / n as f64).abs() < 1e-10);
            assert!(h >= 1. && l >= 0.5);
        }
        assert_eq!(cycle(&[2; 8], 2).1, 1.);
    }
}
