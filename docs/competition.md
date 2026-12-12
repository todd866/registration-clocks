# When competition produces a clock

*Research note · 12 December 2026 · A constructive model for the renewal question in [Poudel, Sailza & Grigolini](https://doi.org/10.3389/fnetp.2026.1948000).*

**Can the timing of one kind of event conceal how the system is organised?** Start with a population of competing units. Give every pair the same opportunity to interact. Each encounter silences one member. Record the first report from the remaining active units. The resulting intervals approach a power law even though each elementary reaction has a constant rate. Changing which units can report makes some of the hidden organisation visible in the next interval.

[Lean derivation](../lean/Competition.lean) · [Axiom audit](../results/axioms/Competition.txt) · [Rust experiment](../examples/competition.rs) · [Results](../results/competition.txt) · [Curves](../results/competition.csv)

![Synthetic first-report curves and cohort decoding accuracy](../results/competition.svg)

## 1. Microscopic assumptions

Start with $N$ active units. An unordered pair of active units meets at rate $2c/N$. The stronger member stays active and the weaker goes quiet. Break ties symmetrically. Each active unit can independently report at rate $b/N$. Here $b,c>0$. Exponential races define the local dynamics in laboratory time. Scale the rates by $N$ to keep aggregate reporting and per-unit competition finite as the population grows.

Set $a=b/c$ and initially use time in units of $1/c$. With $n$ active, the competition and reporting rates are

$$
\lambda_n=\frac{n(n-1)}{N},\qquad \rho_n=\frac{an}{N}.
$$

A competition takes $n$ to $n-1$. A report stops the observation. To produce a renewal train, reactivate the full population after each report and use fresh independent clocks. This last rule is an extra physical assumption. Partial replenishment or persistent environmental noise could produce dependence between intervals. The single-interval results need no replenishment rule. The [autonomous extension](recovery.md) replaces reactivation of the whole population with individual contacts and bounds the resulting dependence across intervals.

There is prior mathematics here. Up to the first report, the **pooled count process** has the same rates after time rescaling as [Kingman's coalescent with mutations, Berestycki §2.3, proof of Theorem 2.9](https://homepage.univie.ac.at/nathanael.berestycki/wp-content/uploads/2022/05/rp3.pdf). Our question concerns the meaning of this process as a registration mechanism and what happens when the reporting rule changes. We make no priority claim for these rates or for the power law.

## 2. From many interactions to one event time

Write $X=n/N$, $h=1/N$ and $T_N$ for the first report time. There are many possible active subsets. Their total rate of losing one member depends only on how many remain. For any function $F$ of the active fraction, with value zero after a report, the generator is

$$
L F(x)=\frac{x(x-h)}{h}[F(x-h)-F(x)]-ax F(x).
$$

First ignore reports. The drift in $X$ is $-x(x-h)$ and the variance accumulated per unit time is $hx(x-h)$. As $h$ shrinks, the drift approaches $-x^2$ and the fluctuations diminish. This suggests $q(t)=1/(1+t)$, the solution of $q'=-q^2$ starting at one.

**The important step is retaining the selection caused by early reports.** Write $S_N(t)=P(T_N>t)$ and use the joint mass of each state *and* no report. For a finite system satisfying the forward equation, Lean proves

$$
\begin{aligned}
E[\mathbf1_{\{T_N>t\}}(X(t)-q(t))^2]&\le 3t/N,\\
\left[S_N(t)-(1+t)^{-a}\right]^2&\le 3a(1+t)t^2/N .
\end{aligned}
$$

The first estimate is unnormalised. For a conditional mean-square error, divide by $S_N(t)$. The second gives convergence at any fixed horizon. Both bounds are conservative. They give little control at times comparable to $N$.

For the proof, apply the generator to the moving squared error. Its drift is a nonpositive term $-\big(2(x+q)+ax\big)(x-q)^2$ plus $h(3x^2-2xq-xh)$, bounded above by $3h$. Integrate. The outward flux is $-S'_N=aE[\mathbf1_{\{T_N>t\}}X]$. Completing the square bounds the derivative of the squared survival error by $a(1+t)$ times the first error. No assumption of independence between activity and survival enters this step.

Returning to laboratory time, the limiting survival, hazard and density exponent are

$$
S(t)=(1+ct)^{-b/c},\qquad H(t)=\frac{b}{1+ct},\qquad \mu=1+b/c .
$$

The power comes from the difference between **pairwise loss and individual reporting**. Removing competition leaves a constant total reporting rate $b$ and an exponential wait. A decreasing hazard alone cannot identify this mechanism. A scalar process with the displayed hazard has exactly the same limiting timing law.

A useful prospective test is to vary the strength of pair inhibition while keeping reporting strength fixed. The inverse hazard should be linear in elapsed time. The intercept $1/b$ should stay fixed as the slope $c/b$ changes. If those two strengths can be calibrated independently, the exponent becomes a prediction. Setting $a=.76$ in the simulation illustrates the paper's $\mu=1.76$ case. The EEG exponent is an input to that parameter choice.

## 3. Where the power law ends

With just one active unit, competition ceases and the final report rate is $a/N$. For any finite population the mean is finite. Let $M_n$ be the mean wait starting at $n$ with the same rate denominator $N$, and $P_n$ the probability of reaching the last unit first. A first-event calculation gives

$$
M_1=N/a,\quad M_n=\frac{N}{n(n-1+a)}+\frac{n-1}{n-1+a}M_{n-1},\qquad
P_n=\prod_{j=1}^{n-1}\frac j{j+a}.
$$

Lean proves $(a-1)M_n=N/n-(N/a)P_n$ and, at $a=1$, $M_N=\sum_{j=1}^N1/j$. The limiting density exponent crosses the finite-mean boundary at $\mu=2$. Even there the finite mean grows only harmonically. The following are exact recursions rounded to two decimals in normalised time.

| Units | $a=.76$ | $a=1$ | $a=1.59$ |
|---:|---:|---:|---:|
| 8 | 4.25 | 2.72 | 1.28 |
| 128 | 12.03 | 5.43 | 1.61 |
| 512 | 18.41 | 6.82 | 1.66 |
| 8,192 | 39.75 | 9.59 | 1.69 |
| Mean of limiting law | Infinite | Infinite | 1.69 |

For $a=.76$ and elapsed time 64, the simulated surviving fractions at populations 8 and 512 were .0007 and .0401. The limiting prediction is .0419. This finite-size cutoff matters to any claim about perennial aging. It is possible to see the power law across a long window in a system whose eventual mean is finite.

## 4. A probe made entirely of timing

Rank the components by strength. Call the strongest fraction $f$ group A. Every encounter across the cut silences a member of B. The number of active A units therefore decreases only in A–A encounters. It follows the very same pure competition process with its own starting population $k=fN$ and the original denominator $N$.

With all units reporting, every assignment of ranks gives the same first-report distribution at **every finite $N$**. One can even use the same random draws for the pair indices, waiting intervals and event choices. That coupling gives identical pooled event times while different members go quiet. Under the full reset rule this works for any number of successive intervals.

If only A can report from the start, the finite law equals the $k$-unit law evaluated at time $ft$. Its initial survival slope is $-af$. Distinct prefix sizes already give distinct timing laws at finite $N$.

### Change the detector during a quiet interval

1. Start with all units reporting. Keep the trials that reach a preassigned time $t$ without a report. Record their fraction too.
2. Switch only the reporting rule. Keep competition running in the actual surviving state. An unchanged detector is the control.
3. Measure the fraction of these trials still quiet $u$ units later.

The large-population prediction, in normalised units, is

$$
P(\text{quiet for }u\text{ more}\mid\text{quiet to }t,\text{switch to A})
\longrightarrow \left(1+\frac{fu}{1+ft}\right)^{-a}.
$$

**Why conditioning is legitimate.** Generate a pure competition path independently of all reports. Conditional on that path, write $X$ for the probability of no pooled report through $t$, $Y$ for no A report through $t$ and $Z$ for no A report through $t+u$. If $W$ is the conditional A survival over the extra interval, then $Z=YW$. The desired finite answer is $E[XW]/E[X]$. In general this differs from $E[Z]/E[Y]$.

Let $B=(1+ft)^{-a}$ and $C=(1+f(t+u))^{-a}$. The first two moments of $Y$ correspond to the selected process at strengths $a$ and $2a$, since squaring pathwise survival doubles the exponent of its integrated hazard. By the first-interval bound they tend to $B$ and $B^2$, so $Y$ tends to $B$ in mean square. Likewise $Z$ tends to $C$. The pointwise bound

$$
|B XW-CX|\le |Y-B|+|Z-C|
$$

then gives the prediction after taking expectations and dividing by $B E[X]$, which has a strictly positive limit. This argument needs no independence between the two types' survival. The path construction, expectation and limit argument are on paper. Lean checks the generator reductions, finite-horizon bound, double-rate identity, pointwise inequality, ratio and separation.

### What the simulation found

Each row uses 40,000 starts with 512 units, $a=.76$, $t=3$, $u=4$. Common random numbers deliberately match pre-switch histories across rows. Exactly 13,851 reached the switch. Each result is a conditional proportion, with Monte Carlo standard error about .004.

| Starting fraction A | Reporter after switch | Simulated quiet fraction | Predicted limit |
|---:|---|---:|---:|
| 25% | All | .58660 | .59050 |
| 75% | All | .58660 | .59050 |
| 25% | A only | .71814 | .70928 |
| 75% | A only | .60328 | .60836 |

Reverse which type wins mixed encounters while preserving all total rates. The pooled trace is still identical under the coupling. The A-only quiet fraction at 25% jumps to .96997. Thus the effect depends on how the hidden competition works. No external readout of an invented memory bit enters the statistic.

## 5. Many independent distinctions through a single type of measurement

Use $d$ pairs of consecutive ranks with fixed total weight per pair. Encode a bit by assigning one third or two thirds of each pair's weight to its stronger member. The $j$th probe admits all ranks through the stronger member of pair $j$. It includes all previous pairs in full, so its active fraction at preparation depends only on bit $j$. This works because the admitted ranks defeat every excluded rank.

For every finite $d$ there are $2^d$ preparations with identical pooled timing laws and distinct ideal response profiles. An ideal countable family uses weights $2^{-(j+1)}$ for $j=0,1,\ldots$. Lean proves injectivity of the resulting profile of limiting response probabilities. This is a family of finite-population limits for fixed probes. Constructing a countable stochastic network and exchanging limits over population, observation time and probe number would require further work.

The simulator uses six ranks in three equal pairs, 144 units, one unit of pooled observation and a three-unit selective window. Each threshold uses fresh cohorts. A bit is inferred by comparing the observed quiet fraction with the midpoint of the two limiting predictions fixed in advance. The displayed run got 8/8 patterns correct, versus 1/8 leaving every detector pooled. Ten additional runs per sample size gave the following results.

| Starts per threshold per pattern | First bit | Second bit | Third bit | Entire pattern |
|---:|---:|---:|---:|---:|
| 500 | 78/80 | 56/80 | 57/80 | 39/80 |
| 4,000 | 80/80 | 76/80 | 63/80 | 61/80 |
| 24,000 | 80/80 | 80/80 | 76/80 | 76/80 |

The unit of decoding is a **repeated preparation**, never a single wait. These scores cannot be inserted into the [single-trial memory bound](deadline.md#how-much-memory-survives-a-common-rhythm). Even one continuously varying scalar could in principle encode all the preparation labels given enough precision.

There is a quantitative reason for losing the later bits. At fractions $0\le f<g$ the limiting response gap is positive and at most

$$
\frac{a u(g-f)}{(1+ft)(1+gt)}.
$$

If that upper bound is at most twice the absolute measurement tolerance, one reading can be consistent with both preparations. Lean proves this by the mean value theorem and a midpoint construction. Time spent waiting before the intervention suppresses distinguishability even with the same underlying preparation. The countably many ideal distinctions do not imply infinite usable information at fixed precision.

### A dimension bound with explicit assumptions

Distinct labels alone do not imply multiple dimensions. Consider a stronger experiment. Continuously vary the fraction assigned to the stronger member of each of $d$ rank pairs, keeping every pair total fixed. Work in the large-population model at an interior preparation, so the $d$ admitted fractions $f_j$ can vary independently in a small open box. Each coordinate of the response vector is a probability of a **timing outcome** over repetitions.

The response to changing just bit $i$ has a nonzero entry only at probe $i$. The finite differences therefore give $d$ linearly independent directions. In the continuous version, let $R_j$ denote the limiting quiet probability at the $j$th probe. Its response matrix is diagonal with

$$
\frac{\partial R_j}{\partial f_j}
=-\frac{au}{(1+f_jt)^2}
  \left(1+\frac{f_j u}{1+f_jt}\right)^{-a-1}<0.
$$

Suppose **all** preparation dependence passes through a common $m$-coordinate differentiable state before the experimenter chooses the probe. Suppose also that each probe's probability is differentiable in that state. The chain rule factors the measured response matrix into a $d$ by $m$ matrix times an $m$ by $d$ matrix. The diagonal has full rank. Consequently **$m\ge d$**.

Lean checks the finite-relation criterion, strict negativity of the scalar derivative and the rank bound given the factorisation. The chain-rule interpretation and the choice of continuous preparations are explicit modelling assumptions. The result applies to smooth summaries of the preparation needed to predict all probe probabilities. A randomly varying scalar whose *distribution* carries many independent parameters escapes the bound if its entire law cannot be summarised by one smooth parameter. So can a model that gets the preparation label separately at the probe. A single fixed series gives no such lower bound.

For a numerical check, [average the effect of each bit](../results/contrast.txt) over the four settings of the other two bits. Entries are changes in the fraction still quiet, in percentage points. Each row measures the response at a different threshold.

| Admitted ranks | Change bit 1 | Change bit 2 | Change bit 3 |
|---|---:|---:|---:|
| First 1 | **−9.84** | +0.01 | +0.16 |
| First 3 | −0.16 | **−3.46** | −0.04 |
| First 5 | +0.35 | −0.26 | **−1.52** |

This finite-difference matrix is strictly diagonally dominant in the displayed synthetic run. These are noisy estimates. The fact that a sample matrix has full rank alone gives no confidence bound on the population rank. For a separate experiment with explicit simultaneous error control, see the [delay count test](timing-echo.md#4-what-the-delay-counts-establish).

For data, vary each preparation coordinate slightly in both directions, randomise probe choice after preparation, and estimate the full response matrix on held-out repetitions. A lower confidence bound on its smallest singular value should exceed the error attributable to finite perturbation size, measurement, cue leakage and model mismatch before interpreting an apparent rank. This would test the dimension claim more directly than classifying a small set of fixed patterns.

## 6. What the ontology gains

The [earlier construction](whole.md) supplied a renewal law at the start. Here microscopic interaction and reporting rates produce the shape of the law. Concentration explains why the collective activity becomes predictable. The symmetry of the pooled detector explains why the winning ranks are invisible. The time of a particular report remains random even in the limit.

In the language of [high-dimensional coherence](https://doi.org/10.1016/j.biosystems.2026.105704), what looks coherent depends on which physical distinctions a measurement registers. The [controller question](https://doi.org/10.1007/s11023-026-09801-z) becomes concrete. A model that merges two preparations because their pooled waits match has to explain how it generates different responses to exactly the same later intervention. A model allowed to retain the relevant rank counts can do so. The experiment tests that retained information.

The model assumes an ordering parameter for microscopic reactions, constant exponential rates, complete mixing, a fixed hierarchy and a selectable reporting channel. It derives a measured clock in those units. It does not derive the existence of physical time, the number of dimensions of a brain, or a cause of meditation. One-dimensional reporting is a choice made by the detector. The ideal infinite profile and the finite-size failure of a sustained power law are distinct predictions.

For a biological test, identify independently manipulable recruitment and inhibition, check that changing the readout does not change the interaction itself, and measure the response at several preassigned delays. A passive change of EEG threshold has no demonstrated equivalence to the selective probe here. The published brain–heart exponents cannot settle this question. The most discriminating observation would be **equal pooled timing laws followed by a preparation-dependent change in the next waiting law under a common intervention**, with attenuation across delay predicted before looking at the later data.

## Reproduce

Run these from the repository root. The Rust code uses an exact exponential race for the stated jump process up to floating-point precision. The plotted predictions are evaluated separately. The renewal limit is never used to generate a microscopic wait.

```sh
cargo run --release --offline --locked --example competition
cargo test --release --offline --locked --example competition
scripts/reproduce.sh
scripts/check-lean.sh
```

The Lean checks assume a subprobability solution of the stated finite weak forward equation. The file does not construct the probability space or certify the Rust implementation. The executable tests cover the common-path coupling, rank cuts, unchanged switch, a silent channel, mean identities and the finite Laplace transform. No personal recordings are included.
