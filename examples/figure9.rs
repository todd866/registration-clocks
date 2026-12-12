//! Exploratory checks on digitised Figure 9 (Poudel et al. 2026).
//! Permute whole heart trajectories. Fixed marginals make the absolute
//! centered cross product equivalent to |Pearson r|, with exact integer ties.
type V = [i64; 9];
type Stages = [V; 3];

fn data() -> [Stages; 2] {
    let mut out = [[[0; 9]; 3]; 2];
    let lines = include_str!("../figure9.csv").lines().skip(1);
    assert_eq!(lines.clone().count(), 9);
    for (i, row) in lines.enumerate() {
        let mut fields = row.split(',');
        assert_eq!(fields.next().unwrap().parse::<usize>().unwrap(), i + 1);
        for stage in 0..3 {
            for modality in &mut out {
                let field = fields.next().unwrap().strip_prefix("0.").unwrap();
                assert_eq!(field.len(), 2);
                modality[stage][i] = field.parse().unwrap();
            }
        }
        assert!(fields.next().is_none());
    }
    out
}

fn cross(x: V, y: V, omit: Option<usize>) -> i64 {
    let (mut n, mut a, mut b, mut ab) = (0, 0, 0, 0);
    for i in 0..9 {
        if Some(i) != omit {
            n += 1;
            a += x[i];
            b += y[i];
            ab += x[i] * y[i];
        }
    }
    n * ab - a * b
}

fn pearson(x: V, y: V, omit: Option<usize>) -> f64 {
    cross(x, y, omit) as f64 / ((cross(x, x, omit) * cross(y, y, omit)) as f64).sqrt()
}

fn visit(p: &mut [usize; 9], start: usize, f: &mut impl FnMut([usize; 9])) {
    if start == p.len() {
        f(*p);
    } else {
        for j in start..p.len() {
            p.swap(start, j);
            visit(p, start + 1, f);
            p.swap(start, j);
        }
    }
}

fn contrast(s: Stages, w: [i64; 3]) -> V {
    std::array::from_fn(|i| (0..3).map(|j| s[j][i] * w[j]).sum())
}

fn gap(x: V, y: V) -> i64 {
    (0..9).map(|i| (x[i] - y[i]).abs()).sum()
}

// Positive when during is closer than the average of the two flanks.
// Units of 1/(2 * 9 * 100) for the subject mean.
fn contraction(h: Stages, e: Stages) -> i64 {
    gap(h[0], e[0]) + gap(h[2], e[2]) - 2 * gap(h[1], e[1])
}

fn main() {
    let [h, e] = data();
    println!("stage   mean_abs_gap   perpendicular   lower_gap   upper_gap");
    for i in 0..3 {
        let g = gap(h[i], e[i]) as f64 / 900.;
        // Each individual coordinate may move independently by 0.005.
        let ties = (0..9).filter(|&j| h[i][j] == e[i][j]).count();
        println!(
            "{}   {:.6}   {:.6}   {:.6}   {:.6}",
            ["before", "during", "after"][i],
            g,
            g / 2f64.sqrt(),
            g - (9 - ties) as f64 / 900.,
            g + 0.01
        );
    }
    let mut p = std::array::from_fn(|i| i);
    let (mut n, mut greater) = (0, 0);
    let observed = contraction(h, e);
    visit(&mut p, 0, &mut |perm| {
        let shuffled = h.map(|v| perm.map(|j| v[j]));
        n += 1;
        greater += i64::from(contraction(shuffled, e) >= observed);
    });
    println!(
        "mean contraction {:.6}, one-sided pairing tail {greater}/{n} = {:.6}",
        observed as f64 / 1800.,
        greater as f64 / n as f64
    );
    println!("contrast   r   leave_one_out_min   leave_one_out_max   abs_r_tail   fraction");
    for (name, w) in [
        ("before", [1, 0, 0]),
        ("during", [0, 1, 0]),
        ("after", [0, 0, 1]),
        ("drop", [1, -1, 0]),
        ("rebound", [0, -1, 1]),
        ("flanks_minus_during", [1, -2, 1]),
        ("after_minus_before", [-1, 0, 1]),
    ] {
        let (x, y) = (contrast(h, w), contrast(e, w));
        let mut count = 0;
        let target = cross(x, y, None).abs();
        visit(&mut p, 0, &mut |perm| {
            count += i64::from(cross(perm.map(|j| x[j]), y, None).abs() >= target);
        });
        let loo = (0..9).map(|i| pearson(x, y, Some(i)));
        let low = loo.clone().fold(f64::INFINITY, f64::min);
        let high = loo.fold(f64::NEG_INFINITY, f64::max);
        println!(
            "{name}   {:.6}   {low:.6}   {high:.6}   {count}/{n}   {:.6}",
            pearson(x, y, None),
            count as f64 / n as f64
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unique_permutations_and_exact_ties() {
        let mut p = std::array::from_fn(|i| i);
        let mut count = 0;
        let mut fixed = [0; 9];
        visit(&mut p, 0, &mut |v| {
            count += 1;
            fixed[v[0]] += 1;
        });
        assert_eq!(count, 362880);
        assert_eq!(fixed, [40320; 9]);
        let x = [0, 1, 2, 3, 4, 5, 6, 7, 8];
        assert_eq!(pearson(x, x.map(|a| 8 - a), None), -1.);
        assert_eq!(cross(x, x.map(|a| a + 9), None), cross(x, x, None));
    }

    #[test]
    fn matches_published_stage_summaries_at_printed_precision() {
        let [h, e] = data();
        for i in 0..3 {
            assert!((pearson(h[i], e[i], None) - [0.82, 0.99, 0.71][i]).abs() < 0.005);
            let d = gap(h[i], e[i]) as f64 / (900. * 2f64.sqrt());
            assert!((d - [0.020, 0.002, 0.030][i]).abs() < 0.0005);
        }
    }
}
