# What survives registration?

Consider two assemblies held to the same rhythm. They register a beat together. Between registrations each may be changing in many ways. A release probe asks whether those changes have left different possibilities for the next beat. This is a way to connect a physical hypothesis about time to a test involving records.

The [smooth trajectory and its corner](clock-shadow.md) give a second example. Adding a delayed reading recovers the total activity, while the dimension of the original space remains unidentified.

## One common value, countably many interacting components

Take the existence of arbitrarily fine physical structure as a premise to explore. The example has countably many coordinates $x_i$, indexed from zero. Let $0<r<1$ and set

$$
w_i=(1-r)r^i,\qquad m=\sum_i w_i x_i.
$$

The mean is defined whenever the weighted sum converges. Every weight is positive, they sum to one and $\sum_i w_i^2=(1-r)/(1+r)$. Suppose initially $x_i=C+\epsilon_i$, with zero conditional means for the residuals given $C$, pairwise conditional uncorrelatedness and uniformly bounded conditional variances $\sigma^2$. The mean converges in mean square and

$$
\Pr(|m-C|\ge d\mid C)\le
\frac{\sigma^2}{d^2}\frac{1-r}{1+r}.
$$

This is concentration around a **common coordinate**. The common signal can carry substantial variation even when the deviation from it is small. Perfectly correlated errors need not concentrate. Connectivity by itself supplies no independence assumption. The weighted sum is a chosen one-dimensional observation. Concentration explains why it is stable under this error model. It does not select this observation or imply that physical reality has infinitely many components.

[Lean](../lean/Registration.lean) checks the weight identities and the final inequality given the second-moment and tail bounds. The conditional probability argument is stated above. [Rust](../src/whole.rs) uses normalized truncations with independent ±1 errors and compares root mean square discrepancies with both finite and infinite formulas. At $r=.99$ and 2,048 coordinates the discrepancy is about .0703 in the simulation and .0709 by calculation.

## The record acts back on the system

At a registration a common innovation $u$ is supplied. Define the event map

$$
x'_i=u+m-x_i.
$$

The new centre is $u$. Perturbing just input $j$ by $d$ changes every other output by $w_jd$. Thus the update genuinely couples every pair, albeit through only one collective quantity. Its action on the remaining coordinates is a reflection, $x'_i-u=-(x_i-m)$. After two writes the original residuals return, irrespective of the intervening innovations. There is no assertion of thermodynamic reversibility of a write. Reversibility refers to this residual update.

Choose any finite set of local measurements. Outside it, add $w_k$ to coordinate $j$ and subtract $w_j$ from a different coordinate $k$. The mean and every measured coordinate remain unchanged. With identical innovations the entire centre trace stays identical, while the hidden pair remains different. `hidden_pair` proves existence beyond any finite set. `new_center`, `connected` and `opposite_residual` check the dynamics.

For an explicit renewal clock, supply independent uniform innovations $u_n$ in $(0,1)$, then use $T_n=u_n^{-1/\alpha}-1$. The common coordinate generates Lomax waits. The event number orders the updates. The durations compare this clock with an external measuring clock. The supplied innovations and the quantile map specify the waiting law. The all-to-all update alone does not generate it. Likewise, a sequence of prescribed updates is an effective description at registration times, without a microscopic derivation of when an oscillator assembly reaches the next alignment.

The [pairwise competition model](competition.md) derives an alternative clock from interacting units and gives a timing-only intervention.

### A candidate origin for the power

In a separate construction take a uniform point in a $k$-ball with radius $Q$. Equivalently use the maximum of $k$ independent uniforms. Then $\Pr(Q\le q)=q^k$. Interpret $Q$ as the success probability per constraint, held fixed until a registration. Require $M$ independent alignments at each unit-rate Poisson opportunity and resample after success. The conditional rate is $R=Q^M$. With $\alpha=k/M$,

$$
S(t)=\alpha\int_0^1r^{\alpha-1}e^{-rt}\,dr
\sim \Gamma(1+\alpha)t^{-\alpha},\qquad \mu=1+\alpha.
$$

The power follows by substituting $x=rt$. The mean diverges for $k\le M$. Increasing $k$ with fixed $M$ concentrates the rate near one. Increasing both proportionally preserves every rate under matched quantiles. This extends the rare-coincidence idea in [Todd (2026)](https://doi.org/10.1016/j.biosystems.2026.105755). It gives asymptotic power scaling, whereas gamma mixing gives an exact Lomax law. Neither $k$ nor $M$ is estimated from EEG. The [passage example](../examples/passage.rs) gives a further alternative via matched reinjection.

## How can a hidden relation affect the next wait?

Here is an explicit statistical readout. At release, let the sign of a residual difference select one of two private weight vectors. During the lock a gate suppresses the private routes. A common registration route and the available local routes race independently, with the first write ending the wait. For reference scale 1, fixed base $b>0$, gate $g\ge0$, scales $a_j>0$ and nonnegative weights $v_j$,

$$
S_g(t)=(1+t)^{-b}\prod_j(1+t/a_j)^{-gv_j},\qquad
h_g(t)=\frac b{1+t}+g\sum_j\frac{v_j}{a_j+t}.
$$

Each factor is a Lomax survivor, obtainable by mixing exponential rates with a gamma law of the corresponding shape and rate parameter $a_j$. Omit zero-weight routes. The common law at $g=0$ is blind to the residual. At release the log-time hazard $t h_g(t)$ approaches $b+g\sum_j v_j$. Moving weight among scales changes the finite-lag curve even at constant tail exponent.

The example [pulse.rs](../examples/pulse.rs) sets $a=(1/256,1/16,1,16)$, $d=(-1,18,-33,16)$ and $v_j^\pm=B(|d_j|\pm .9d_j)/68$. It takes $g=1$ when open and $b=.76$. The choice $B=.07$ before and $.10$ after illustrates the reported lower-branch indices for participant 8. The overshoot is an input. Simply reopening the same routes to their old weights would return to baseline. Stronger alignment can make one target easier to hit while merging several opportunities to register distinct changes. The merging is a physical hypothesis represented by the gate.

The preparations agree on initial hazard, limiting exponent and tail prefactor. Their released hazards cross at $17/16$ in these model units. For the first wait after release at lag .5, the survival difference is +.03893 after eight writes and −.03893 after nine. A control that discards the residual and draws a fresh fair sign gives zero difference conditional on earlier preparation. At each count the two models have exactly the same pooled distribution when the two preparations are balanced. See [the simulated ranges](../results/pulse.txt).

### What dimension means here

[Pulse.lean](../lean/Pulse.lean) separates three questions.

- `locked_lags` shows that delayed copies of the single-parameter hazard $b/(1+t)$ already span an infinite-dimensional linear space. A scalar age variable suffices to generate that law.
- `infinite_contrasts` shows that transferring weight from scale 1 to different scales $a>1$ gives linearly independent changes in the open hazard at fixed tail exponent.
- `release` identifies any finite set of weights from exact conditional hazards at as many distinct positive lags as known distinct scales, for known base and nonzero gate. This is a Cauchy interpolation result. `memory` requires any exact controller answering all those probes to distinguish the preparations.

These are response curves estimated across repeated matched trials. Close scales can make inversion unstable. Neither the linear span nor the finite identification theorem bounds physical dimension from a single trace. A small clocked controller retaining one bit matches the two-preparation example exactly.

## Can a silent event leave a memory?

In [the two-clock equivalence](renewal.md), a coin is tossed at each latent renewal. A change in the coin sign is visible. This fair-coin rule has an independent probability of one half of changing the sign on each toss, even conditional on the previous sign. Ask whether the hidden preparation reverses on **every toss** or **only when the sign changes**.

Suppose $n$ underlying events occurred, of which $J$ were independently detected with probability $p$ per event. Let the release score be the product of the observed change in the hidden orientation (a sign relative to preparation) and $(-1)^J$. For the first mechanism, a detected write multiplies the score by +1, a missed write by −1. Thus

$$
\mathbb E[(-1)^{n+J}\mid n]=(2p-1)^n.
$$

For the second mechanism this product is identically one given perfect preparation and readout. With fair sign redrawing, the first score averages to zero for every positive $n$. When $n$ is unknown, its mean reduces to the probability of zero underlying events. At finite age this is exactly $A(a,t)$ from the renewal calculation. The same binary record therefore supports two predictions for the extra probe, **persistence versus one**. Conditioning on at least one visible change removes the zero-event term but also alters the count distribution. Use the unconditional prediction or explicitly model that selection.

For eight actual events and detection probability .90 the first expected score is only .168. Counting ordinary stripe transitions as if they were known underlying events can destroy a real parity contrast. The separate probe needs a pre-specified relation that survives entrainment and can be read after it ends. A reference phase difference, or the sign of a behavioural response to a delayed instruction, would require independent validation. The score assumes no false positives, independent misses and a perfect sign readout. The scalar sign trace cannot provide that independent probe by itself.

The [Lean proof](../lean/Registration.lean) checks the recursion, the fair case and the mixture over counts. [Rust](../src/whole.rs) checks the attenuation against 200,000 trials per detection setting. The claim about a stored orientation is the proposed experimental extension to the earlier clock conversion.

A frozen orientation also reproduces the first mean score under fair redrawing. The [deadline experiment](deadline.md) separates that alternative and gives a memory bound that accounts for information in the visible record.

## An experiment that could fail

Prepare matched but distinguishable relative-phase histories. Randomize entrainment and release schedules. Compare the first post-release event at different numbers of actual registrations over comparable elapsed durations and at comparable counts over different durations. Record respiration, motion, final phase and recent cue timing. Separate assigned cues from observed registrations. Selecting only successful responses can bias the comparison.

Choose the lag, tolerance, measurement bands and model comparisons on calibration data. Test held-out sessions or people. Does preparation add predictive information after accounting for the observed lock, elapsed time and respiration? Does one extra registration reverse the contrast and a second restore it? Absence of reversal with adequate precision counts against this two-cycle hypothesis. A common-drive model or a controller with the retained bit should be allowed to win. Testing for growing memory demand would require many independently manipulated histories and later probes.

The amplitude of the simulated effect and the particular parity rule are illustrative. No physiological law requires an eight-to-nine beat reversal.
