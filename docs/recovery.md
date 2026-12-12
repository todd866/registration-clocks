# Can the system make the next interval itself?

*12 December 2026 · A mathematical model and a timing experiment for [Meditation-induced coherence and perennial aging](https://doi.org/10.3389/fnetp.2026.1948000).*

A report used to reactivate every component at once in our [competition model](competition.md). Here a report produces one short-lived signal. Individual contacts do the work of recovery, while competition continues. **At finite speed, the last wait can affect the next one. In a fast-recovery limit, any fixed block of waits approaches a renewal law.** Those statements hold at different time resolutions.

[Lean](../lean/Recovery.lean) · [Axiom audit](../results/axioms/Recovery.txt) · [Rust](../examples/recovery.rs) · [Synthetic output](../results/recovery.txt)

![Long waits are almost equally frequent for instantaneous reset and local recovery at L = 4, but ordered pairs distinguish them.](../results/recovery.svg)

## A test using ordered waits

The distinction between renewal and modulation is an established question in [Allegrini, Barbi, Grigolini & Paradisi (2006)](https://doi.org/10.1103/PhysRevE.73.046136). Here we ask whether a specific mechanism predicts a measurable difference between adjacent intervals. Choose two thresholds $s<l$ before analysing the sequence. Define

$$
\Delta=P(T_{j+1}>l\mid T_j>l)-P(T_{j+1}>l\mid T_j\le s).
$$

This bounded statistic is defined even when a model lacks a finite mean interval. It uses immediately adjacent pairs, with no wraparound. An intermediate wait is never removed from the sequence to join its neighbours.

In the synthetic runs at $s=1,l=4$, instant reset and local recovery at speed $L=4$ give nearly the same fraction of long waits, 29.21% and 29.32%. Their contrasts are −0.06 and +5.97 percentage points. The chart uses 60,000 consecutive intervals per condition following 1,000 discarded events. The bars use the standard deviation of 20 non-overlapping batch estimates divided by $\sqrt{20}$ and multiplied by two. They describe simulation variation and are approximate.

For an independent check, the same thresholds were applied to new runs of 12,000 intervals. The local model gave 1,150/3,564 long waits after a long wait versus 1,315/4,855 after a short one. The difference was +5.18 points, with a two-sided permutation value of .001. The reset control gave +0.17 points and .857. These values describe synthetic sequences only.

### Try one recording locally

Provide one uninterrupted sequence of complete, positive waits, one number per line in time order. Lines beginning with # are comments. Blank lines, missing values and nonpositive durations are rejected. The example thresholds below are in model units. Replace them with values in the same units as the recording.

```sh
cargo run --locked --offline --release --example recovery
cargo run --locked --offline --release --example recovery -- --gaps waits.txt 1 4
```

The second command reads only the supplied file and prints counts, the signed difference, and $(1+\#\{|\Delta_{\rm shuffled}|\ge|\Delta|\})/1000$ using 999 seeded permutations. Each permutation retains precisely the original waits. At least two short and two long waits are needed so both denominators remain defined under permutations. Small groups still give imprecise estimates.

Analyse sessions and stages separately. Keep recording breaks and omitted or censored events out of adjacent pairs. Prespecify thresholds on independent calibration data and account for multiple tests. The null for shuffling is exchangeability of complete intervals within the analysed segment. Trends, breathing, missed events, event selection and time-varying drive can all affect the result. A small permutation value cannot identify the cause. A zero contrast cannot establish renewal either. The published scaling exponents are insufficient for this test.

## The autonomous rules

In units of inverse competition strength let $n$ of $N$ units be active, $k$ signals be live, and $a>0$ be the relative report strength. Each transition has a time-independent microscopic rate. There is no scheduled recovery period. Overlapping signals are allowed.

| Reaction | Total rate | Effect |
|---|---:|---|
| Two active units meet | $n(n-1)/N$ | One goes quiet |
| Active unit reports | $an/N$ | Add one signal, record one time stamp |
| Signal reaches a quiet unit | $rk(N-n)$ | Reactivate one unit |
| Signal expires | $dk$ | Remove one signal |

The measured report is a physical event in the model. An observer records it passively. Rust simulates the count process by exponential races. The counts suffice because the pooled rates ignore rank and identity. This is an exact projection of the well-mixed local rules. Any hidden ranks still have to be tested by a [selective intervention](competition.md#4-a-probe-made-entirely-of-timing). Pooled data alone admit a small count model.

The mechanism still assumes an underlying time parameter, all-to-all access, energy for reactivation, and an emission at each report. It derives a sequence of measured intervals without a global reset. It does not explain the existence of time or supply measurements of a brain's interaction rates.

For the background control each quiet unit wakes at a constant rate $\gamma$ unrelated to reports. Its mean-field activity obeys $x'=\gamma(1-x)-x^2$. At equilibrium $x_*>0$ the limiting report rate is constant. We set $x_*=\log(5)/4$ and $\gamma=x_*^2/(1-x_*)$ to match the target survival at time 4. At time 16 the simulated background survival is .0072 against .1138 for full reset. Matching one threshold gives a weak test.

## Why rapid recovery gives a renewal limit

Start with all units active and no signal. For any past just after the $j$th report there are $1\le k\le j$ live signals. Until the next report, we may run the dynamics with reporting suppressed and independently accumulate a report hazard of $a n/N$. The signal lifetimes remaining at this stopping time are exponential by memorylessness. The total report rate is bounded by $a$, so finitely many reports occur in any finite observation window almost surely.

### How many units are ready when the last signal expires?

Let $U$ be the time for all $k$ signals to expire in the suppressed process. Its mean is $H_k/d$, where $H_k$ is the $k$th harmonic number. Only the last stage with one signal is needed to bound the fraction still quiet.

Write $h=1/N$. During that stage, $X=n/N$ has drift $r(1-X)-X(X-h)$. Let $x$ and $y$ be the mean active fractions at entry and expiry. If $v_i$ denotes expected occupation time at fraction $x_i$ during the stage, then the exit probability there is $dv_i$ by the constant expiration rate. Integrating the drift until expiry gives

$$
d(y-x)=r(1-y)-q,\qquad
q=d\sum_i v_i x_i(x_i-h)\in[0,1].
$$

Consequently $E[1-X(U)]\le(d+1)/(d+r)$ even after many overlapping signals. This is an unconditional expectation for the suppressed path. Conditioning on no actual report before clearance would bias it.

### Conditional error for one gap

Let $S_N$ be the fresh finite-population survival in the original competition model. Given a suppressed trajectory through $U$, define $w$ as the conditional probability of no report through $\min(t,U)$. Write $g$ for survival over $(t-U)_+$ from the active count at clearance with no live signal, and $z$ for fresh survival over that same shorter duration. The desired survival is $E[wg]$.

- Both $1-w$ and $z-S_N(t)$ lie between zero and $aU$. They contribute in opposite directions to $wg-S_N(t)$.
- Couple two competition processes after clearance, one initially full and the other initially at $X(U)$. They lose a unit together at the smaller rate. Only the larger count suffers the excess losses. Their fractional separation never exceeds $1-X(U)$. Coupling common report rates then gives $|g-z|\le at(1-X(U))$.

Taking expectations yields a bound uniform over the prior history with $k$ live signals,

$$
\left|P(T_{j+1}>t\mid\text{past})-S_N(t)\right|
\le aH_k/d+at(d+1)/(d+r).
$$

With $d=L$, $r=L^2$, the right side becomes $a(H_k+t)/L$. The earlier [finite-population calculation](competition.md#2-from-many-interactions-to-one-event-time) bounds the additional discrepancy between $S_N(t)$ and $(1+t)^{-a}$ by $\sqrt{3a(1+t)t^2/N}$.

### More than a one-wait fit

For $m$ successive waits from the stated preparation and thresholds $0\le t_i\le B$, condition on the history at each report. The first gap has fresh law. Subtract the product of the target probabilities one factor at a time. Every multiplying probability is at most one, so

$$
\left|P(T_1>t_1,\ldots,T_m>t_m)-\prod_{i=1}^m(1+t_i)^{-a}\right|
\le m\sqrt{3a(1+B)B^2/N}
+(m-1)a(H_m+B)/L .
$$

For fixed $m$ and $B$ this goes to zero as both $N$ and $L$ grow. The estimates can be loose at practical sizes. This controls finite collections of intervals. The argument does not interchange this limit with an infinitely long recording, an equilibrium initial condition or a growing number of thresholds.

## What survives at high timing resolution?

For a fresh preparation, let $m(t)$ and $q(t)$ be the first and second moments of the active fraction weighted by the indicator of no first report yet. A report at $t$ selects histories in proportion to their current activity. Because the report itself leaves activity unchanged, the conditional instantaneous rate of a second report immediately afterwards is

$$
R(t)=a\frac{q(t)}{m(t)}.
$$

This is a rate at the right boundary, defined via conditional densities. At time zero $m=q=1$. The competition generator at full activity gives $m'(0)=-(1-h)-a$ and $q'(0)=(1-h)(-2+h)-a$, with $h=1/N$. Thus

$$
R'(0)=-a(1-1/N)^2.
$$

**For every finite recovery speed and $N>1$, the first two gaps retain dependence.** An independent second gap would have constant conditional initial rate. Instant reset instead gives $R(t)=a$ at every $t$. No choice of finite signal speed changes this derivative. It changes the width of the time interval in which the effect can be seen.

For a measurement bin of width $w>0$, the probability of a second event in that bin divided by $w$ differs from $R(t)$ by at most $a(r+1+a)w$. Before the second report at most one signal is live. The absolute derivative of the killed active fraction is bounded by $r+1+a$, accounting for recovery, competition and report loss. The report flux and mean value theorem give the bin estimate. The bound applies to a first and second report from a fresh preparation. Overlapping signals in later gaps require a different bound.

In 60,000 fresh paired trials per rule, the simulator used matched first waits across the local mechanisms. The mean immediate rates after first waits of at most 1 and over 4 were .5673 and .0696 at every local speed. These rates use the simulator's internal active count. A detector has only finite windows. At $L=1$, a second report arrived within .05 in 2.724% and .442% of those groups respectively. At $L=256$ the corresponding fractions were 3.516% and 3.727%. At high speed the observed finite-bin difference is small even though the initial rates differ.

## The cost of restoring activity

The rapid-recovery limit gives each emitter a contact rate $r$ **per quiet unit**. It permits aggregate contact capacity proportional to population. Suppose instead that an isolated signal gets total attempt rate $C$ and chooses a uniformly random target. Its per-unit rate is $C/N$. If only one unit is active initially, the expiry balance gives

$$
E[X(U)]\le \frac{1+C/d}{N}.
$$

With $d=16$ and a start from one active unit, the Rust code solves the finite backward equations for expected active fraction at expiry. It also simulates 10,000 trials for each row and checks the deterministic solution against the rate equations.

| Units | Per-unit contact rate 256 | Total attempt rate 256 |
|---:|---:|---:|
| 32 | 93.98% | 34.74% |
| 128 | 93.83% | 11.68% |
| 512 | 93.80% | 3.21% |
| 2,048 | 93.79% | 0.82% |

This rules out a single fixed-budget signal rapidly restoring a positive fraction from this depleted state as $N$ grows. The [neighbour relay experiment](relay.md) tests distributed propagation with at most three outgoing links per unit. An all-to-all graph alone does not supply the physical resources to keep the measured clock running.

## Verification boundary

The [Lean file](../lean/Recovery.lean) checks the last-emitter occupancy bounds given the balance equations, the clearance recurrence, the pathwise and integrated survival bounds, the block product inequality, the instantaneous derivative and finite-window estimates. It also checks the contact-budget implication. The finite Markov construction, conditional coupling, identification of occupancy and moment equations with that construction, and asymptotic interpretation are mathematical arguments in this note. The Lean file does not construct the stochastic process or verify the Rust binary. The results are predictions of this model. Establishing a physiological interpretation requires a validated mapping between reports and recorded events.

To reproduce all numerical results run `scripts/reproduce.sh` from the repository root. To audit the proofs with the pinned Lean dependencies installed, run `scripts/check-lean.sh`. No participant data are needed.
