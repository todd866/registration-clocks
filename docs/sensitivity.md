# Sensitivity of the Chi reanalysis

The archived reference results use the upper fifth (20%) of inter-crossing waits. An earlier version of the methods page said "upper tenth"; the code and the archived numbers always used 20%. The original comparison below shows what changes when the fraction is 10%. Both runs use the public recordings.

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

## The original 10% and 20% comparison

- **Direction.** Both estimators rise in seven of eight participants at either fraction. C7 falls at both.
- **Classification relative to μ = 2.** At 20%, three participants start below 2 by the Hill estimate and two by survival regression. At 10%, none does by either estimate. The starting regime is therefore set by the choice of tail fraction, not by the data alone.
- **Size of the change.** It differs by estimator and fraction; for C2 it ranges from +0.80 to +1.81.

These results do not by themselves establish a transition between finite-mean and infinite-mean renewal regimes. With eight participants, seven rises give an exact two-sided sign-test p-value of 0.0703, so the cohort result is exploratory.

## Event-definition sweep

The sweep uses all eight Chi participants and both recordings for each participant. It measures waits in annotated elapsed seconds between successive events within a segment. A gap above 2 seconds starts a new segment. For the mean and median rules, each recording supplies its own threshold. The upward-only rule uses each recording's mean RR and accepts only transitions from at or below the mean to above it. The fixed pre-meditation rule uses the participant's before-record mean for both recordings. The pooled rule uses a single mean across all beats in both recordings, weighted by their beat counts. Each stripe grid starts at 0 ms. An event occurs when successive RR values fall into different bands (lower edge included, upper edge excluded), with one event at the later beat even if it jumps across several boundaries.

For each recording and event rule, the sweep attempts Hill and log-survival regression on the largest `floor(fraction × number of waits)` waits. Hill uses only strict exceedances of the next-lower wait. Regression uses the nominal top ranks, including ties. A fit with fewer than 20 usable tail waits is skipped. The output records the reason and a null estimate. There were 37 skipped recording fits per estimator, all for fewer than 20 tail waits.

```sh
CHI_DATA="$PWD/data" cargo run --locked --bin sensitivity > results/sensitivity.json
```

A specification is one event rule, fraction and estimator. Change is the during estimate minus the before estimate. A pair contributes only when both fits succeed. Of **112** attempted specifications, **98** had all eight pairs. The mean change was positive in **93 of 98**, and **62 of 98** had at least seven rises. Across the **110** specifications with any paired estimates, **104** had a positive available-pair mean and **62** had at least seven observed rises. The other two specifications, both at 5% with upward crossings, had no paired estimate. The tables show the range of mean changes among complete specifications using the six-decimal changes in the [sweep results](../results/sensitivity.json).

| Event rule | Attempted | Complete | Positive mean, complete | ≥7 rises, complete | Mean change range, complete |
|---|---:|---:|---:|---:|---:|
| Record mean | 14 | 12 | 12 | 12 | 0.790191 to 1.320057 |
| Record median | 14 | 12 | 12 | 12 | 0.731431 to 1.370066 |
| Upward record mean | 14 | 10 | 10 | 10 | 0.869064 to 1.977560 |
| Fixed pre-meditation mean | 14 | 10 | 10 | 0 | 0.478582 to 0.994306 |
| Pooled mean | 14 | 12 | 12 | 10 | 0.671950 to 1.283413 |
| 20 ms stripes | 14 | 14 | 9 | 0 | -0.291427 to 0.364500 |
| 50 ms stripes | 14 | 14 | 14 | 9 | 0.095980 to 0.941091 |
| 100 ms stripes | 14 | 14 | 14 | 9 | 0.499741 to 1.025535 |

| Tail fraction | Attempted | Complete | Positive mean, complete | ≥7 rises, complete | Mean change range, complete |
|---|---:|---:|---:|---:|---:|
| 5% | 16 | 6 | 5 | 3 | -0.291427 to 1.025535 |
| 10% | 16 | 12 | 12 | 6 | 0.172966 to 1.348897 |
| 15% | 16 | 16 | 16 | 9 | 0.133390 to 1.579645 |
| 20% | 16 | 16 | 15 | 11 | -0.065620 to 1.845372 |
| 25% | 16 | 16 | 14 | 11 | -0.191975 to 1.977560 |
| 30% | 16 | 16 | 15 | 11 | -0.068488 to 1.970552 |
| 40% | 16 | 16 | 16 | 11 | 0.014069 to 1.648124 |

| Estimator | Attempted | Complete | Positive mean, complete | ≥7 rises, complete | Mean change range, complete |
|---|---:|---:|---:|---:|---:|
| Hill | 56 | 49 | 46 | 30 | -0.291427 to 1.977560 |
| Log-survival regression | 56 | 49 | 47 | 32 | -0.110158 to 1.300082 |

All five threshold rules and both coarser stripe rules had a positive mean change in every complete specification. The 20 ms stripe rule had a positive mean change in nine of 14 and never reached seven rises. The fixed pre-meditation mean also never reached seven rises, even though its complete-specification means were all positive. The smallest complete-specification mean was −0.291427 (20 ms stripes, Hill, 5%) and the largest was +1.977560 (upward record mean, Hill, 25%).

## Participant C2

At 20%, both estimates rise under all five threshold rules and the 50 and 100 ms stripe rules. Both fall with 20 ms stripes. The record mean, fixed pre-meditation mean and pooled mean give identical waits for C2. The table gives before → during for the number of waits and both fits.

| Event rule | Waits | Hill μ | Log-survival μ |
|---|---:|---:|---:|
| Record mean | 345 → 468 | 1.838489 → 3.653038 | 1.916766 → 3.164220 |
| Record median | 375 → 450 | 1.858220 → 3.488325 | 1.924897 → 2.956993 |
| Upward record mean | 172 → 233 | 2.122137 → 4.446280 | 2.096303 → 3.403629 |
| Fixed pre-meditation mean | 345 → 468 | 1.838489 → 3.653038 | 1.916766 → 3.164220 |
| Pooled mean | 345 → 468 | 1.838489 → 3.653038 | 1.916766 → 3.164220 |
| 20 ms stripes | 3181 → 2681 | 4.133570 → 3.786066 | 4.155358 → 4.135172 |
| 50 ms stripes | 1911 → 1370 | 2.954884 → 3.477334 | 3.128638 → 3.911294 |
| 100 ms stripes | 1030 → 714 | 2.474209 → 3.485630 | 2.606389 → 3.643596 |

The ≤2 versus >2 classification also depends on the fit. C2's before estimate is below 2 for both estimators at 20% with record-mean crossings and above 2 for both at 10%. The 20 ms stripe direction depends on the tail fraction and estimator. The table compares changes under those two event rules.

| Tail fraction | Record mean, Hill | Record mean, log-survival | 20 ms stripes, Hill | 20 ms stripes, log-survival |
|---|---:|---:|---:|---:|
| 5% | Skipped | Skipped | +0.522947 | +0.975515 |
| 10% | +1.372254 | +0.801204 | +0.802532 | +0.579821 |
| 15% | +1.647180 | +1.059576 | -0.678093 | +0.307268 |
| 20% | +1.814549 | +1.247455 | -0.347504 | -0.020185 |
| 25% | +1.759272 | +1.350964 | +0.168683 | -0.041369 |
| 30% | +1.591382 | +1.393703 | +1.409615 | +0.238480 |
| 40% | +1.451335 | +1.457849 | -0.477923 | +0.488096 |

## Block bootstrap

For record-mean crossings at 10% and 20%, 1,000 replicates draw overlapping moving blocks of 20 consecutive waits with replacement (SplitMix64 seed 20261215). Each eligible starting position has equal probability. Blocks stay within recording segments. Each replicate resamples before and during independently to the original wait count, truncating the final block where needed, then refits both fractions and computes the paired change. Segments shorter than 20 waits contributed no blocks, which excluded 12 original waits from the C7 during-record block pool and 19 from C8's. Intervals are the 2.5th and 97.5th percentiles with linear interpolation. All intervals used all 1,000 replicates.

| Participant | Hill change, 10% | Log-survival change, 10% | Hill change, 20% | Log-survival change, 20% |
|---|---:|---:|---:|---:|
| C1 | [1.807661, 6.891148] | [0.782918, 8.564680] | [2.049473, 4.431199] | [1.412101, 5.502244] |
| C2 | [0.682674, 3.629662] | [0.163455, 1.807240] | [1.251755, 3.112576] | [0.745453, 2.435174] |
| C3 | [0.385721, 1.854985] | [0.040007, 1.801824] | [0.274197, 1.058079] | [0.371310, 1.306827] |
| C4 | [0.811229, 3.775799] | [-0.419109, 3.762950] | [1.811847, 4.177373] | [0.537424, 3.700547] |
| C5 | [1.049291, 3.389366] | [1.451956, 3.391724] | [0.635781, 1.545141] | [1.066247, 2.106840] |
| C6 | [-0.386840, 1.337079] | [-0.496948, 1.409078] | [-0.206358, 0.952038] | [-0.284250, 1.125930] |
| C7 | [-0.733773, 0.201266] | [-0.517257, 0.338698] | [-0.507910, -0.006759] | [-0.430928, 0.076920] |
| C8 | [-0.221745, 2.104852] | [-0.585706, 2.025104] | [0.601734, 2.070676] | [-0.019458, 2.020051] |

C2's change interval excludes zero for both estimators at both fractions. Both before intervals include μ = 2 at both fractions. The full results contain before, during and change intervals for every participant.

| C2 tail fraction | Estimator | Before interval | During interval |
|---|---|---:|---:|
| 10% | Hill | [1.804657, 2.605702] | [2.843320, 5.649526] |
| 10% | Log-survival | [1.906893, 2.625791] | [2.527981, 3.951204] |
| 20% | Hill | [1.698329, 2.123197] | [3.164998, 4.993419] |
| 20% | Log-survival | [1.799685, 2.208932] | [2.784331, 4.354914] |

## Pareto and conditional exponential at 20%

For each recording and event rule, both distributions are fit by maximum likelihood to the same strict exceedances above the Hill threshold `u` at 20%. The Pareto shape is `μ − 1` and the conditional exponential rate is the reciprocal of the average excess over `u`. Each fit counts one parameter and treats `u` as fixed. The reported AIC difference is exponential minus Pareto, so positive values favor Pareto. Span is `log10(max wait / u)`.

| Event rule | Pareto lower AIC | Exponential lower AIC | Span in decades |
|---|---:|---:|---:|
| Record mean | 14 | 2 | 0.644807 to 1.792264 |
| Record median | 15 | 1 | 0.647927 to 1.793733 |
| Upward record mean | 13 | 3 | 0.377685 to 1.312041 |
| Fixed pre-meditation mean | 15 | 1 | 0.581939 to 1.818633 |
| Pooled mean | 14 | 2 | 0.739789 to 1.874220 |
| 20 ms stripes | 9 | 7 | 0.544481 to 0.916292 |
| 50 ms stripes | 6 | 10 | 0.658657 to 1.191572 |
| 100 ms stripes | 9 | 7 | 0.584427 to 1.800899 |

Pareto has lower AIC in 95 of 128 comparisons. All fitted spans are under two decades. With record-mean crossings, C2 favors Pareto before and during (AIC differences +34.388512 and +26.106325, spans 1.792264 and 0.764239 decades). With 20 ms stripes, C2 favors Pareto before (+52.207317, 0.875963 decades) and the exponential during (−14.940152, 0.771850 decades).

## Limits

A positive cohort mean is common across the tested specifications. Agreement across participants, C2's change with fine stripes, and classification around μ = 2 depend on the analysis choices. Successive waits can be dependent. The block bootstrap preserves ordering within each sampled block, and dependence beyond 20 waits may still affect the intervals. AIC uses a likelihood that treats waits as independent, so the comparisons are descriptive. Finite recordings and dropouts censor long waits, and the sweep fits only complete inter-event waits. Eight participants give limited precision about the cohort. These fits cannot establish a change of renewal regime.
