# Methods, evidence and reproduction

This is an independent mathematical companion to [Poudel, Sailza & Grigolini (2026)](https://doi.org/10.3389/fnetp.2026.1948000). The project does not include the Naam Jap recordings, private correspondence or an unpublished analysis pipeline.

## Evidence map

| Article | Reproducible here | Boundary |
|---|---|---|
| §2 and §4.4, recording and rapid transitions | The synthetic example knows its latent events exactly. The optional Chi analysis reads elapsed beats. | No reconstructed scalp EEG, artefact rejection, empirical mode decomposition, subjective mode selection, Hilbert envelope or rapid-transition significance tests. |
| §3, testing memory | [Delay experiments](timing-echo.md) test discrete states, quadratic response dimension and continuous encoders with a response bound. | A controlled reversal, fixed deadline, fresh preparations, blinded challenges and specified model classes. Synthetic counts. |
| §3, interpreting an inferred clock | [A corner in a measured history](clock-shadow.md) tests a projected maximum and a delayed estimate against a known smooth trajectory. | Specified dynamics and hypothetical rate calibration. The whole observed history admits a planar realisation. |
| §3, first two reports | [One network for competition and recovery](local-clock.md) gives a degree criterion and a test with recovery disabled. | Simple undirected regular graphs, synthetic preparations, a size-dependent relative speed and a two-report horizon. |
| §3, aging and renewal | [Matched recovery networks](relay.md) compare the first two reports and the one-count probability. | Local recovery links, well-mixed competition and a speed scale that varies with population. Synthetic preparations only. |
| §3, successive intervals | [Local recovery](recovery.md) tests whether the duration of one interval affects the next. | The finite-block result concerns a fresh preparation. The separate permutation test requires exchangeability under the null. |
| §3, possible microscopic mechanism | [Pairwise competition](competition.md) derives a finite-time survival bound and tests selective reporting. | Proposed dynamics, synthetic cohorts and a limiting law. The physical rates and rank-selective intervention have no EEG calibration here. |
| §3, Manneville events and perennial aging | [ParallelConstruction.lean](../lean/ParallelConstruction.lean) checks the discrete mass, mean and second-moment thresholds and exponent conversions. [baselines.rs](../src/baselines.rs) simulates ensemble renewal rates, intermittent maps and phase returns. | The discrete p-series argument is a threshold calculation. The continuous renewal asymptotic is a theoretical input. |
| §§4.1–4.3, modified diffusion entropy and survival | [observables.rs](../examples/observables.rs) runs all three walking rules. [pulse.rs](../examples/pulse.rs) compares event and laboratory origins, plus dependent ordering at fixed marginal law. | A stripe change need not be a crucial event. The fraction inferred from the first waiting-time lag in Eqs. 15–16 depends on the fast and slow decomposition. |
| §§4.5–4.7, spectrum, detrending and return statistics | Synthetic Welch and DFA1 measurements. Lean checks the algebra of the reported estimates and the relation between $\beta$ and $\mu_R$. | No independent estimate of the original survival fit, spectrum, return-to-origin exponent or DFA record. Algebraic agreement under the paper's mappings does not make separate measurements redundant. |
| §§4.8–4.9, subordination and aging | [Registration.lean](../lean/Registration.lean) and [main.rs](../src/main.rs) separate the waiting law, event map and origin. [Detailed derivation](renewal.md). | Exact discrete-time recursion up to floating point rounding. The continuous limiting relations need the stated assumptions. |
| §5.1, Naam Jap | Re-read all nine panels of Fig. 9. Compare paired exponents by stage and change. Explore a shared affine gate. | The points have limited graphical precision. No raw evidence for phase entrainment, causal coupling or latent dimension. |
| §5.2, Chi | [physionet.rs](../src/physionet.rs) computes a separate crossing analysis on the public heartbeat records. | Different event definition. The dataset has no corresponding EEG or measured breathing waveform for this comparison. |
| Concluding interpretation | [Countably connected construction and release test](whole.md). | Neither renewal aging nor the proposed memory dynamics establishes a claim about biological longevity, quantum dynamics or consciousness. |

## Numerical choices

### Exact discrete clock

The default binary uses $S(t)=(1+t)^{1-\mu}$ and positive integer waits. Each renewal redraws the next waiting time independently. The printed table compares one-step probability mass, the fresh correlation and two aged responses. The first column of mass corresponds to using the printed Eq. 44 operator literally. The second sums the renewal-count probabilities by conditioning on the last jump. See [all 257 lags](../results/clocks.csv).

### Walking rules and observation bias

For each exponent, 40,000 independent fresh paths use the same renewal ticks across three walks. In Rule 1 the position takes an independent ±1 step at a renewal. In Rule 2 it moves at velocity ±1 throughout each interval and redraws velocity at renewals. In Rule 3 it counts renewals. At each of 16, 32, 64, 128, 256 and 512 bins, build the exact integer histogram including zero and regress Shannon entropy on log width. Natural logarithms are used throughout. These are finite-scale fits.

At $\mu=1.76$ the three illustrative slopes are .353, .998 and .653. The paper's asymptotic predictions for the idealized rules are .38, 1 and .76. Short records, binning and the chosen fit range matter. At $\mu=2.29$ and $2.59$ the Rule 3 asymptotes go the other way, from approximately .775 to .629. Inferring the branch from a decrease in $\delta$ alone is ambiguous.

For a separate single synthetic velocity trace per row (65,536 bins), DFA1 integrates the demeaned signal, removes linear trends in nonoverlapping blocks and regresses log RMS fluctuation on log width. Welch uses demeaned segments of length 512, a Hann taper, half overlap and positive frequency bins 3–48. Synthetic fine crossings use bands of width .25 after adding a sinusoid of amplitude .16 and period 24. Coarse crossings use width 1.5 without a sinusoid. This contrast changes two conditions together. It illustrates sensitivity, without isolating either effect.

In [pulse.txt](../results/pulse.txt) the same event-count increments are read from every complete start or from starts following a registration, including the known preparation at zero. There are 64 paths per law and three nested record lengths. A binary train with $N$ writes and window width $w$ has at most $wN$ nonempty starts (`window_coverage`). When $N/L\to0$ over length $L$, fixed-width uniform-start histograms concentrate at zero. Their finite-alphabet entropy tends to zero. An event-start analysis asks a different conditional question. At 1,048,576 bins the two median slopes are .210 and .653 for $\mu=1.76$, against .515 and .516 for a geometric clock. This comparison makes no assumption about unpublished choices in the original MDEA code.

The dependent control advances a uniform phase by $\pi/4$ with probability .9, otherwise refreshing it uniformly. Folding it into a uniform percentile supplies the same one-wait distribution as independent draws. The bounded score $\cos(\pi S(T))$ then has correlation $.9^k\cos(k\pi/4)$ at event lag $k$. The sample correlation of raw waits in Fig. 2 is a different statistic. On the untruncated infinite-mean branch the population variance of waits is undefined. An iid renewal interpretation of $\delta$ needs separate justification when using ordered intervals.

### Phase and passage controls

The baselines compare a bounded irrational rotation, diffusive phase returns, independent intermittent sequences, common driving, direct coupling, noisy Adler oscillators and reinjection at a quadratic bottleneck. The shared-drive and directly coupled examples both reach phase agreement above .999. The illustrative independent intermittent pair has small phase agreement despite matching input exponents. These are synthetic alternatives to a causal interpretation of Fig. 9.

In [Passage.lean](../lean/Passage.lean) the outgoing flow $\dot x=x^{p+1}/p$ has remaining time $x^{-p}-1$ to exit at 1. A reset with CDF $x^q$ gives $T=U^{-p/q}-1$. A quadratic bottleneck with $q=.83$ and a flatter bottleneck with $p=1/.83$, $q=1$ agree on every matched quantile. [Numerical quadrature](../examples/passage.rs) compares the actual vector fields. Passage intervals between three geometrically spaced calibrated levels distinguish these models. The same distinction can disappear under a power readout. A free Adler pair does not in itself supply a reset ensemble.

## Figure 9

[figure9.csv](../figure9.csv) records the horizontal RR and vertical O1 estimates by participant and stage to the nearest hundredth. The extraction uses pixels from the embedded PDF raster. To check it with Poppler and the journal PDF, run

```sh
python3 scripts/figure9.py /path/to/article.pdf | diff - figure9.csv
```

The script checks geometry and marker bounds, so a different PDF layout can require recalibration. [figure9.rs](../examples/figure9.rs) recomputes mean distances, leave-one-out correlations and exact pairing tails by permuting whole heart trajectories across people. The test assumes exchangeability across people under the pairing null. Multiple exploratory contrasts are reported. It does not simulate random assignment of meditation.

| Digitised quantity | Before | During | After |
|---|---:|---:|---:|
| Mean O1 δ | .760 | .709 | .806 |
| Mean RR δ | .743 | .708 | .781 |
| Mean absolute gap | .0278 | .0033 | .0422 |
| Across-person correlation | .815 | .991 | .709 |

Correlations of the two **changes** are .477 for the drop and .095 for the rebound. With nine participants these are descriptive. A more restrictive model supposes both channels respond affinely to the same scalar coordinate with fixed gains within each participant. Write $A,C$ for heart and EEG post minus during and $B,D$ for pre minus during. A common interpolation fraction requires $B=uA$ and $D=uC$. For these positive rebounds and intermediate pre levels, the smallest uniform adjustment to all six coordinates is $|CB-AD|/[2(A+C)]$. [Pulse.lean](../lean/Pulse.lean) proves the lower bound and the equal-and-opposite residual construction attaining it. Four participants exceed .005, one exceeds .010 and all fit by .011177. This is a rounding sensitivity calculation for our chosen restriction, with no estimate of sampling uncertainty.

## Optional Chi check

[PhysioNet Meditation v1.0.0](https://physionet.org/content/meditation/1.0.0/) supplies the 16 Chi signal files, RECORDS and 58 headers used here. Use Python 3.10+ to fetch only those files and verify the published SHA-256 digests. The directory is ignored by Git.

```sh
python3 scripts/chi.py --fetch
CHI_DATA="$PWD/data" scripts/reproduce.sh
```

Or set `CHI_DATA` to a pre-existing v1.0.0 `data` directory. The public source is acknowledged in [SOURCES.md](../SOURCES.md). No raw recordings are bundled.

From elapsed seconds and heart rate obtain RR as 60/HR. Split at gaps above 2 seconds. Measure crossings in either direction of each record's mean RR. By default, fit the upper fifth (20%) of inter-crossing durations by Hill and log-survival regression. In the archived 20% run, both estimates rose during meditation in seven of eight paired records. For C2, Hill gives 1.838 to 3.653 and survival regression gives 1.917 to 3.164. These are fitted exponents for this crossing rule and tail fraction. The comparison alone cannot establish a transition between finite-mean and infinite-mean renewal regimes. [Archived Chi run](../results/baselines-chi.json)

For a single run at a different fraction, set `CHI_TAIL_FRACTION` to a number strictly between 0 and 1. Both fits require at least 20 tail observations, and Hill counts only strict exceedances of its threshold. The JSON records the fraction in `physionet.estimators.hill_tail_fraction`. The reference reproduction script uses the default.

```sh
CHI_DATA="$PWD/data" CHI_TAIL_FRACTION=0.10 cargo run --locked --offline --release --bin baselines
```

The measured exponent depends on which events are registered as well as on the underlying waiting law. In the Lean model, timing actual sign changes combines a geometric number of latent waits into a single observed wait. A separate construction shows how a power in the registration rule changes the exponent of the measured distribution. [Visible waiting-time transform](../lean/Registration.lean#L116) · [Registration exponent](../lean/Pulse.lean#L159)

What changes at a 10% tail is recorded in [sensitivity.md](sensitivity.md).
