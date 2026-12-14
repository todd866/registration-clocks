# Sensitivity of the Chi reanalysis to the tail fraction

The archived reference results use the upper fifth (20%) of inter-crossing waits. An earlier version of the methods page said "upper tenth"; the code and the archived numbers always used 20%. This page records what changes when the fraction really is 10%. Both runs use the repository's own code on the public recordings:

```sh
CHI_DATA="$PWD/data" CHI_TAIL_FRACTION=0.20 cargo run --locked --release --bin baselines
CHI_DATA="$PWD/data" CHI_TAIL_FRACTION=0.10 cargo run --locked --release --bin baselines
```

Estimated exponent before → during meditation, mean-crossing events:

| Participant | Hill, 10% tail | Hill, 20% tail | Survival regression, 10% | Survival regression, 20% |
|---|---|---|---|---|
| C1 | 2.866 → 5.827 | 2.388 → 5.342 | 2.684 → 4.498 | 2.619 → 5.007 |
| C2 | 2.120 → 3.492 | 1.838 → 3.653 | 2.096 → 2.897 | 1.917 → 3.164 |
| C3 | 2.160 → 3.031 | 1.977 → 2.619 | 2.482 → 3.086 | 2.141 → 2.903 |
| C4 | 2.072 → 3.931 | 1.759 → 4.456 | 2.237 → 2.828 | 1.944 → 3.289 |
| C5 | 2.293 → 4.223 | 2.150 → 3.193 | 2.492 → 4.715 | 2.303 → 3.788 |
| C6 | 2.713 → 3.138 | 2.512 → 2.978 | 2.629 → 2.951 | 2.631 → 3.010 |
| C7 | 2.377 → 2.154 | 2.317 → 2.006 | 2.623 → 2.511 | 2.400 → 2.197 |
| C8 | 2.624 → 2.989 | 2.062 → 3.144 | 2.438 → 2.519 | 2.309 → 2.724 |

## What holds and what does not

- **Direction.** Both estimators rise in seven of eight participants at either fraction. C7 falls at both.
- **Classification relative to μ = 2.** At 20%, three participants start below 2 by the Hill estimate and two by survival regression. At 10%, none does by either estimate. The starting regime is therefore set by the choice of tail fraction, not by the data alone.
- **Size of the change.** It differs by estimator and fraction; for C2 it ranges from +0.80 to +1.81.

These results do not by themselves establish a transition between finite-mean and infinite-mean renewal regimes. With eight participants, seven rises give an exact two-sided sign-test p-value of 0.0703, so the cohort result is exploratory.

## Not yet covered here

An outside audit reports further sensitivity that this repository has not yet reproduced: dependence on how events are defined (crossings of fixed stripes of 20, 50 and 100 ms, where the finest stripes reverse the direction for C2), block-bootstrap intervals, and comparison with an exponential tail. The fitted tails span under two decades, successive waits are not independent, and finite recordings censor long waits. A sweep over event definitions is the next addition.
