//! Exhaustive comparison of binary phase records with graph connectivity.
//! Vertex labels are arbitrary. Bit positions encode sets, never event times.
use std::collections::BTreeSet;

fn edges(n: usize) -> Vec<(usize, usize)> {
    (0..n).flat_map(|i| (0..i).map(move |j| (i, j))).collect()
}

// A bit tells whether two phases differ by a half-turn.
fn read(x: usize, pairs: &[(usize, usize)]) -> usize {
    pairs
        .iter()
        .enumerate()
        .fold(0, |r, (k, &(i, j))| r | ((((x >> i) ^ (x >> j)) & 1) << k))
}

fn closure(n: usize, pairs: &[(usize, usize)], mask: usize) -> usize {
    let mut reach: Vec<usize> = (0..n).map(|i| 1 << i).collect();
    for (k, &(i, j)) in pairs.iter().enumerate() {
        if mask & (1 << k) != 0 {
            reach[i] |= 1 << j;
            reach[j] |= 1 << i;
        }
    }
    for k in 0..n {
        for i in 0..n {
            if reach[i] & (1 << k) != 0 {
                reach[i] |= reach[k];
            }
        }
    }
    pairs
        .iter()
        .enumerate()
        .fold(0, |r, (k, &(i, j))| r | (((reach[i] >> j) & 1) << k))
}

#[derive(Debug, PartialEq)]
struct Stats {
    masks: usize,
    classes: usize,
    comparisons: usize,
    incomparable: usize,
    redundant: usize,
    extensions: usize,
}

fn audit(n: usize) -> Stats {
    assert!((2..=5).contains(&n));
    let pairs = edges(n);
    let masks = 1 << pairs.len();
    let mut kernels = vec![0u64; masks];
    let mut closures = Vec::new();
    for (mask, kernel) in kernels.iter_mut().enumerate() {
        // Distinct assignments x,y agree on mask iff their XOR is in its kernel.
        for delta in 0..(1 << n) {
            if read(delta, &pairs) & mask == 0 {
                *kernel |= 1u64 << delta;
            }
        }
        closures.push(closure(n, &pairs, mask));
    }
    let mut redundant = 0;
    let mut extensions = 0;
    for a in 0..masks {
        for b in 0..masks {
            assert_eq!(
                kernels[b] & !kernels[a] == 0,
                closures[a] & !closures[b] == 0
            );
        }
        for k in 0..pairs.len() {
            let b = a | (1 << k);
            if b == a {
                continue;
            }
            extensions += 1;
            if kernels[b] == kernels[a] {
                redundant += 1
            } else {
                assert_eq!(kernels[b].count_ones() * 2, kernels[a].count_ones());
            }
        }
    }
    let classes: BTreeSet<_> = closures.into_iter().collect();
    let mut incomparable = 0;
    for &a in &classes {
        for &b in &classes {
            if a < b && a & !b != 0 && b & !a != 0 {
                incomparable += 1;
            }
        }
    }
    Stats {
        masks,
        classes: classes.len(),
        comparisons: masks * masks,
        incomparable,
        redundant,
        extensions,
    }
}

// Same four phase values for both detectors. For the RelationOnly gate,
// quarter-turn inputs give 1/2 for antipodes and 1 otherwise.
// For each possible pair of configurations, store the mask of comparisons
// which distinguish them. Subset closure then tests every missing reading.
fn four_states(n: usize, signed: bool) -> (usize, usize) {
    let pairs = edges(n);
    let m = 1usize << pairs.len();
    // Fix a common phase origin since both detectors are shift invariant.
    let mut observations = Vec::new();
    for x in 0..4usize.pow((n - 1) as u32) {
        let mut result = 0usize;
        for (k, &(i, j)) in pairs.iter().enumerate() {
            let d = ((x >> (2 * i)).wrapping_sub(x >> (2 * j))) & 3;
            let out = if signed { d } else { usize::from(d == 2) };
            result |= out << (2 * k);
        }
        observations.push(result);
    }
    let mut possible = vec![0usize; m];
    for &a in &observations {
        for &b in &observations {
            let delta = a ^ b;
            let mut changed = 0;
            for k in 0..pairs.len() {
                if (delta >> (2 * k)) & 3 != 0 {
                    changed |= 1 << k;
                }
            }
            possible[changed] |= changed;
        }
    }
    // Union all disagreement sets contained in the unobserved mask.
    for k in 0..pairs.len() {
        for mask in 0..m {
            possible[mask] |= possible[mask & !(1 << k)];
        }
    }
    let mut classes = BTreeSet::new();
    let mut redundant = 0;
    for known in 0..m {
        let all = m - 1;
        let inferred = all ^ possible[all ^ known];
        assert_eq!(
            inferred,
            if signed {
                closure(n, &pairs, known)
            } else {
                known
            }
        );
        classes.insert(inferred);
        redundant += (inferred & !known).count_ones() as usize;
    }
    (classes.len(), redundant)
}

fn main() {
    println!(
        "labels,masks,classes,ordered_checks,incomparable_pairs,redundant_additions,all_additions,unsigned_classes,unsigned_redundant"
    );
    for n in 2..=5 {
        let s = audit(n);
        assert_eq!(four_states(n, true), (s.classes, s.redundant));
        let (unsigned, extra) = four_states(n, false);
        println!(
            "{n},{},{},{},{},{},{},{unsigned},{extra}",
            s.masks, s.classes, s.comparisons, s.incomparable, s.redundant, s.extensions
        );
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn same_inputs_different_detectors() {
        assert_eq!(four_states(5, true), (52, 3620));
        assert_eq!(four_states(5, false), (1024, 0));
    }
    #[test]
    fn partitions() {
        for (n, expected) in [(2, 2), (3, 5), (4, 15), (5, 52)] {
            assert_eq!(audit(n).classes, expected);
        }
    }
    #[test]
    fn kernel_shortcut_matches_every_pair() {
        let pairs = edges(4);
        for x in 0..16 {
            for y in 0..16 {
                assert_eq!(read(x, &pairs) ^ read(y, &pairs), read(x ^ y, &pairs));
            }
        }
    }
    #[test]
    fn unknown_offsets_erase_exact_decodability() {
        for q in [2, 3, 5, 7] {
            for a in 0..q {
                for b in 0..q {
                    for m in 0..q {
                        let written = (m + a + q - b) % q;
                        assert_eq!((written + b + q - a) % q, m);
                        for n in 0..q {
                            let candidate = (written + q - n) % q;
                            assert_eq!((candidate + n) % q, written);
                            assert_eq!(candidate == (a + q - b) % q, n == m);
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn unoriented_overlap_loses_transitivity() {
        // Three equally spaced phases. Cosine distinguishes equal vs unequal only.
        let overlap = |x: [u8; 3]| [x[0] == x[1], x[1] == x[2], x[0] == x[2]];
        let a = overlap([0, 1, 2]);
        let b = overlap([0, 1, 0]);
        assert_eq!(a[..2], b[..2]);
        assert_ne!(a[2], b[2]);
    }
}
