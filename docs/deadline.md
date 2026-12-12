# What do we lose by dropping the timeouts?

**Research extension · 12 December 2026.** A silent event is an underlying update that leaves the monitored sign unchanged. Can it reverse a second, prepared relation? [Allegrini et al. (2005), Eq. 20](https://arxiv.org/pdf/cond-mat/0409600#page=5) already convert the waiting law for coin tosses to the waiting law for observed sign changes. The question here concerns an extra measurement, made at the first visible change **or at the deadline**, including when the visible sign has never changed.

[Lean proof](../lean/Release.lean) · [axiom audit](../results/axioms/Release.txt) · [Rust experiment](../examples/deadline.rs) · [numerical output](../results/deadline.txt)

## An ambiguity in the original proposal

At a fixed time, write $V=(-1)^J$ for the parity of the number of observed sign changes and $H=\pm1$ for the orientation of the second relation relative to its preparation. The previous contrast was $\mathbb E[HV]$. With independent fair redrawing, the mean of $V$ is the probability that there was no underlying event. When every underlying event toggles $H$, conditioning on the underlying count gives exactly the same answer for $\mathbb E[HV]$.

A frozen relation $H=1$ also gives that answer, even though it never changes. The previous score distinguishes the specific pair of mechanisms originally compared. It cannot by itself establish memory of silent events. The new experiment tests a different implication, including the response on trials without a visible change.

## A finite protocol

1. Prepare a binary relation with a known starting orientation. Prespecify how a later probe distinguishes the two orientations independently of the monitored sign.
2. Let the process run until the first visible change or deadline $T$, whichever comes first. Read the orientation **after** that update. Include an event at the deadline. Read the orientation at $T$ on every trial without a visible change too.
3. Use these four outcomes. All probabilities below refer to the full set of prepared trials.

| Outcome | Orientation reversed | Orientation unchanged |
|---|---:|---:|
| Visible change by the deadline | $A$ | $B$ |
| Deadline with no visible change | $C$ | $D$ |

No observation of the underlying count is required. A timeout still needs a valid orientation measurement. Losing that measurement is genuine missing data and is outside this result.

## Population theorem

At each step, a running trial can have a visible change, a silent reversal or neither. Every visible change reverses the relation and ends observation. The probability of a silent reversal must be $k$ times the probability of a visible change in each running orientation, for a common $k\ge0$. Both rates can vary with time, age and orientation. They may be zero. Histories can be grouped into orientation states when their aggregate probabilities obey the same rule.

Then at **every finite deadline**

$$
B+C=k(A-B).
$$

The proof is a conservation calculation. Let $a$ and $b$ be the incoming masses of new visible changes from the initially aligned and reversed orientations. $A$ and $B$ increase by $a$ and $b$. Among the trials still running, the reversed mass $C$ changes by $ka-kb-b$. Thus $B+C$ increases by $k(a-b)$ and $A-B$ increases by $a-b$. Both start at zero. The [Lean file](../lean/Release.lean) proves this by induction over arbitrary finite lists of steps, including positivity, mass conservation, and a drift formula when the ratio restriction fails.

If there is any chance of a visible change, $A>B$. The population ratio is unique. Omitting timeouts and using only $B/(A-B)$ understates it by **exactly $C/(A-B)$**. This is a property of probabilities. Sampling noise can make an estimated denominator close to zero or negative.

A concrete parametrization has opportunity probability $\ell$, visibility $p$ given an opportunity, and reversal probability $r$ given an invisible opportunity. The two transition probabilities are $\ell p$ and $\ell(1-p)r$. Therefore

$$
k=\frac{(1-p)r}{p}.
$$

Under the fair-coin convention $p=1/2$, the estimand $k$ equals $r$. A visible-only rule predicts $B+C=0$. Reversal at every opportunity predicts $A=2B+C$. A frozen orientation gives $A=C=0$ and $B>0$ if any visible change occurs, excluding the entire nonnegative-ratio model with accurate readout.

**Identification limit.** The triples $(\ell,p,r)=(1/2,1/2,1/2)$ and $(3/4,1/3,1/4)$ both give visible probability $1/4$ and silent reversal probability $1/8$. The whole step agrees, even though the reversal probabilities differ by a factor of two. Without visibility calibration, the measurement identifies a rate ratio. A crossing threshold applied to EEG does not automatically satisfy the fair-coin assumption.

## Unknown readout error and a falsifiable restriction

Suppose the probe independently reports the wrong orientation with the same probability $\varepsilon<1/2$ in both orientations, for hits and timeouts, at every deadline. Using the **observed** cells, set $X=A-B$ and $Y=B+C$. Lean proves

$$
Y=\varepsilon+kX.
$$

Two deadlines with different $X$ identify the intercept and slope. An independent third deadline tests the line without another fitted parameter. When the magnitude of the vertical error at each of the first two deadlines is bounded by $\eta$, slope error is at most $2\eta/|X_2-X_1|$. Very close contrasts are uninformative. This bound takes $\eta$ as an input and supplies no statistical confidence level by itself.

A robust design would calibrate readout and visibility independently, assign deadlines in advance, reserve new trials for the third test, allow for repeated measures within participants and report uncertainty on the joint cells. With imperfect visibility, false positives, delayed probes, multiple updates collapsed into the same sample, or changing error rates, the model needs revision. The common ratio and the rule for what a visible change does are substantive assumptions.

## Rust check

These are synthetic population checks with finite sampling, independent of the published recordings. The simulation starts integer Lomax renewals at zero, prepares the relation at the chosen age without restarting the clock, and monitors until first change or deadline. Each row uses 200,000 fresh trials with $p=.5$, $r=.6$ and perfect orientation readout.

| Density exponent | Age | Deadline width | Excluding timeouts | Including timeouts |
|---:|---:|---:|---:|---:|
| 1.76 | 0 | 1 | .000 | .597 |
| 1.76 | 0 | 8 | .325 | .602 |
| 1.76 | 0 | 128 | .568 | .601 |
| 1.76 | 256 | 64 | .510 | .594 |
| 2.59 | 0 | 8 | .503 | .603 |
| 2.59 | 256 | 64 | .598 | .601 |

A separate simulation uses a true error rate .08. Deadlines 1 and 128 give slope .580 and intercept .084. At deadline 8 the predicted $Y$ at the measured $X$ is .2693, with .2692 observed. Changing only the reversal rule to $r=.1$ on that third cohort gives .3594 predicted and .1283 observed. These are examples of a constraint passing and failing under known generators. They are neither effect estimates for people nor a recommendation for the required number of trials.

## Relevance to meditation

The result applies to dynamic event rates without a fitted waiting-time exponent. That makes it relevant to aging clocks. It requires an extra, independently validated readout. [Figure 9 of Poudel, Sailza and Grigolini](https://doi.org/10.3389/fnetp.2026.1948000) has paired scaling exponents. Neither those exponents nor the public Chi heartbeat records contain the four outcome probabilities above. The theorem cannot be retroactively tested on them.

The construction provides a way to ask whether an unreported change alters a prepared relation. A two-state hidden controller is sufficient to generate this effect. Inferring a large substrate would require independent manipulations of many relations and a lower bound on the predictive resources required across those manipulations. Priority for this particular protocol has not been established.

## How much memory survives a common rhythm?

A single bit can implement the orientation rule above. To ask about the size of the surviving memory, run a separate experiment. Randomly choose one of $n$ equally likely preparations, apply the same rhythmic input, then ask a blinded decoder to identify the preparation from the release response. Include all trials. Withhold labels, preparation cues and any earlier trace from the decoder. Any timing cue or other information that can reach the decoder has to be counted as part of the channel.

Assume all influence of the preparation on the guess passes through $m$ possible classical states at release. Write $p_{is}$ for the probability of state $s$ after preparation $i$ and $g_{si}$ for the probability of guessing $i$ from state $s$. For each state the decoder has at most one unit of probability to distribute among its guesses. The elementary counting bound in `success_budget` is

$$
nP(\text{correct})=\sum_s\sum_i p_{is}g_{si}\le\sum_s\sum_i g_{si}\le m.
$$

With eight preparations, a one-bit mechanism can score at most 25%. A **population** accuracy of 75% requires at least six distinguishable states. These are hypothetical values. In data, use a lower confidence limit for held-out accuracy and account for dependence within participants. If outside cues could add at most $e$ to success probability, `states_needed` gives $m\ge n(P(\text{correct})-e)$. The cue bound must come from independent evidence.

### What if the visible clock already carries information?

Allow the decoder to see a finite record $X$ as well as the release response. Let $q=\sum_x\max_i P(X=x,I=i)$ be the best possible accuracy for guessing preparation $I$ from the record alone. Each joint mass $P(X=x,I=i,S=s)$ is bounded by the maximum in that sum. Applying the counting argument for every record and memory state gives the stronger comparison in `record_budget`,

$$
P(\text{correct with record and release})\le m q.
$$

For example, if the record alone allows at most 20% and the joint decoder achieves 75%, the model needs at least four possible memory states beyond the recorded information. A poor classifier scoring 20% does **not** supply this upper bound on optimal accuracy. One option is to randomize preparations under a replayed cue sequence independent of the label, keep all other pre-release information from the decoder and count any other route to the response in the memory budget. Equality of two fitted scaling exponents does not imply identical records.

The link to the dimensionality hypothesis is conditional. If corrected accuracy stays above a fixed positive value as the number of preparations grows without bound, `no_uniform_budget` rules out every fixed finite state budget. A single continuous variable with enough precision could still encode the labels. This bound counts distinguishable states, and says nothing by itself about the number of physical axes or components. To relate it to dimension, one would also need defensible bounds on dynamic range, noise and resolution per coordinate.

Run `cargo run --release --offline --example deadline` and `scripts/check-lean.sh` from the project root with the pinned Lean dependencies installed.
