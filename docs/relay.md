# Same first wait, different clocks

*12 December 2026 · A model of how the wiring of a recovery signal changes an event sequence.*

Can two assemblies agree exactly on their first event, yet keep different time afterwards? Here they can. Each unit has the same number of recovery neighbours in both assemblies. The only difference is how those neighbours are connected. At the specified relative speed, the balanced network approaches a renewal process. The elongated network approaches a Poisson process in $\log(1+t)$. The first waiting law is the same in both.

[Lean results](../lean/Relay.lean) · [Axiom report](../results/axioms/Relay.txt) · [Rust simulation](../examples/relay.rs) · [Numerical output](../results/relay.txt)

![Two equal-degree recovery trees, different event counts, and a reversal in the conditional second wait.](../results/relay.svg)

Here competition is well mixed. A [second construction](local-clock.md) uses the very same links for competition and recovery. Its two first waits agree only in the limit.

## The question for renewal theory

[Allegrini, Barbi, Grigolini & Paradisi (2006)](https://doi.org/10.1103/PhysRevE.73.046136) compared processes with the same marginal waiting law and different dynamics. [Boettcher, Robe & Sibani (2018)](https://doi.org/10.1103/PhysRevE.98.020602) contrasted renewal and log-Poisson accounts of aging in disordered materials. We ask when two such clocks can come from the same microscopic competition law. The connection to [Poudel, Sailza & Grigolini (2026)](https://doi.org/10.3389/fnetp.2026.1948000) is a proposed test of renewal from repeated preparations. The model has no calibration to a participant's EEG or heart rhythm.

A first wait begins at a known preparation. A later interval starts at a registered event, when the population may still carry the effects of earlier activity. Randomly cropping a continuous trace does not reproduce either preparation reliably.

## One change to the physical model

Retain [competition](competition.md) among $N$ units. In laboratory time, each active pair meets at rate $2c/N$ and a uniformly chosen member goes quiet. Each active unit reports at rate $ac/N$. Use competition time $t=c\,t_{\mathrm{lab}}$. With $n$ active units the total loss and reporting rates in these units are $n(n-1)/N$ and $an/N$. Start with all units active and all links empty.

Only **recovery** is local. The competition term still assumes well-mixed interactions, with bounded total participation rate per unit. Replace the [single emitter](recovery.md) by these rules.

1. Every edge has a one-bit pending flag in each direction. Each direction has an independent rate-one exponential service clock in laboratory time. It can deliver only when armed. Repeated requests merge and do not postpone the next delivery.
2. A report arms the reporter's outgoing links. Reporting alone leaves the active set unchanged.
3. Delivery clears that flag, wakes the receiver if quiet and arms the receiver's other outgoing links. Even an active receiver forwards the message. There is no immediate return along the incoming edge. Forwarding continues even if the sender later goes quiet.

Both networks are trees on $N=2^{d+1}-1$ labelled units. Write $m=(N-1)/2$. In the balanced tree the parent of unit $v>0$ is $\lfloor(v-1)/2\rfloor$. In the comb, units $0$ through $m-1$ form a spine. Each has one leaf, with an extra leaf at the far end. Unit 0 has degree two, the other internal units have degree three and every leaf has degree one in **both** trees. The per-unit outgoing service rate is at most three. An isolated report still requires $N-1$ deliveries to span the system. The work is distributed.

The main comparison sets $c=1/\sqrt N$ in both networks. A fixed competition window now lasts $\sqrt N$ times as long in the laboratory. This is a consequential assumption about relative speeds. At fixed laboratory duration and fixed microscopic rates, even a branching wave from a single source reaches a vanishing fraction as $N$ grows.

## What can be tested by counting to two?

Write $S(t)=(1+t)^{-a}$. At every finite $N$, no link is armed before the first report, so common random draws give exactly equal first times in the two networks. In the limit that first survival is $S$. For repeated, independently prepared windows of length $H$, let $p_0$ and $p_1$ be the probabilities of zero and exactly one report.

| Quantity | Renewal | Log-Poisson |
|---|---|---|
| $p_0$ | $S(H)$ | $S(H)$ |
| Survival of a second gap of length $u$ after a first wait $s$ | $S(u)$ | $S(s+u)/S(s)=S(u/(1+s))$ |
| $p_1$ | $\int_0^H a S(s) S(H-s)/(1+s)\,ds$ | $-p_0\log p_0$ |

Lean proves that the renewal integral is **strictly smaller** than $-p_0\log p_0$ for every $a,H>0$. For $0<s<H$, $(1+s)(1+H-s)>1+H$. Thus $S(s)S(H-s)<S(H)$. Integrate against $a/(1+s)$. The inequality concerns probabilities. A sample may depart from it.

For $a=.76$ and $H=6$, both predict $p_0=.22789$. The predictions for $p_1$ are .22840 and .33702. The renewal integral in Rust uses midpoint quadrature. Event times in the simulation are generated directly by exponential races, independently of these predictions.

| Units | Paired starts | Zero, both | One, balanced | One, comb | Comb minus balanced |
|---:|---:|---:|---:|---:|---:|
| 63 | 16,000 | .2241 | .2071 | .2024 | −.0047 |
| 255 | 12,000 | .2292 | .2039 | .2262 | +.0223 |
| 1,023 | 10,000 | .2242 | .2126 | .2514 | +.0388 |
| 4,095 | 8,000 | .2221 | .2191 | .2991 | +.0800 |
| 16,383 | 6,000 | .2200 | .2262 | .3043 | +.0782 |

Every first report censored at $H$ agreed in all 52,000 paired starts. The simulation stops at the second report for this statistic. At the largest size the paired standard error of the difference is .0072. The comb remains appreciably below its limiting prediction. The small system shows no clear separation. No monotone finite-size ordering is assumed.

**An important confound.** The function $-p\log p$ is concave. Lean checks that a finite mixture of Poisson intensities can also give a one-count deficit. Known initial states, fixed window lengths, calibrated perturbations, matched rates, and stratification within participant and condition matter. Neither a fitted exponent nor a deficit in pooled windows identifies this wiring. Test the dependence on the earlier interval too.

## Why the clocks separate

### Balanced tree

A directed message traverses a simple path because there are no cycles and it never backtracks. With independent service clocks, any particular path of length $l$ takes a sum of $l$ mean-one exponential durations. At exponential tilt $1/2$, its moment is $2^l$. A merged request inherits the next delivery. One can follow every initial message using the same edge clocks, even when their paths share edges.

After a report, temporarily suppress further reports. In addition to the new wave, allow any previous pending traffic. At most $2N$ directed bits are armed. Each has at most $N$ destinations and $l\le 2d$. Let $U$ be the time in laboratory units for all this traffic to clear. Bounding the exponential of a maximum by a sum gives

$$
E[e^{U/2}]\le 2N^2\,2^{2d}\le N^5,\qquad E[U]\le 10\log N .
$$

Every vertex gets the new signal or was its active source. Any unit quiet at clearance must have suffered a loss after activation. Competition makes at most $N$ losses per unit of competition time in expectation. The suppressed clearance schedule depends only on message clocks and initial pending bits. Thus the expected fraction still quiet is at most $c E[U]$.

The [recovery coupling](recovery.md#conditional-error-for-one-gap) now bounds the conditional gap survival error relative to fresh finite-population competition by $10a(1+t)c\log N$. Add the [fresh survival bound](competition.md#2-from-many-interactions-to-one-event-time) and telescope the conditional errors across any fixed number of intervals. If $c\log N\to0$, the result is a renewal limit on bounded competition horizons. Intervals need not be independent at finite $N$.

### Comb

A distance shell about any vertex contains at most six vertices. For each target at distance $l$, the probability of arrival by physical time $v$ equals the probability of at least $l$ ticks of a unit-rate Poisson clock. Summing those tails over $l\ge1$ gives $v$. Hence at most $6v$ destinations per report are reached in expectation. Overlapping requests may share service. Counting their paths separately is an upper bound on the number of deliveries.

There are at most $aH$ reports in expectation through competition time $H$. Consequently the expected number of deliveries is at most $6aH^2/c$. Couple the active count with a second population having pure competition and no recovery. Couple the downward jumps in common at the smaller rate and assign excess deaths to the larger count. The difference in counts cannot exceed the number of deliveries.

The pure population fraction concentrates around $q(t)=1/(1+t)$ by the competition bound at report strength zero. Use common rate-$a$ report proposals, accepting with probability equal to the actual active fraction in one system and $q(t)$ in the reference. The chance of any mismatch through $H$ is bounded by the expected number of mismatches, at most

$$
aH\left(\sqrt{3H/N}+\frac{6aH^2}{cN}\right).
$$

Thus if $cN\to\infty$, the report process on a bounded window approaches a deterministic-intensity Poisson process with cumulative intensity $a\log(1+t)$. In that sense **the logarithm of elapsed time acts as the clock**. The same choice $c=1/\sqrt N$ meets both networks' conditions.

The bounds are for fixed horizons. They may exceed one at the simulated sizes. They establish the direction of the limiting argument and provide no small-error guarantee for the plotted populations.

## A sharper experiment at an intermediate speed

Now use the balanced tree with $c=\tau/(2d)$ and fix $\tau>0$. An isolated signal reaches most of a large balanced tree around competition time $\tau$. It does not reactivate everyone instantly. This motivates a delayed-reset prediction for the **second** gap.

Here is the concentration argument. The first reporter is uniform over labels by exchangeability of the tie-breaking and report rates. Before the first event no link is active. For a uniformly chosen target independent of the reporter, both depths divided by $d$ tend to one. The fraction of vertices more than $k$ levels above the bottom is at most $2^{-k}$. The probability the pair shares an ancestor at level $k$ is also at most $2^{-k}$, by summing the squared subtree fractions there. Consequently their distance divided by $2d$ tends to one in probability. Conditional on length $l$, travel time in competition units has mean $cl$ and variance $c^2 l$. The random target's arrival time therefore concentrates at $\tau$.

Equivalently, the expected fraction of vertices reached outside any fixed band around $\tau$ vanishes. Markov's inequality gives concentration of that fraction without assuming independent paths. Suppress the second report while integrating its hazard. Before the band, early arrivals affect a vanishing fraction. At the end of a band of half-width $\epsilon$, the missing fraction is bounded by the exceptional fraction plus losses over $2\epsilon$ time. Later arrivals are also exceptional. Coupling the loss counts on either side with pure competition and sending $\epsilon$ to zero gives the delayed-reset expression for fixed windows. This argument concerns one fresh wave. It does not establish a general law for many overlapping waves at intermediate speed.

Given first wait $s$ and a probe window $u\ge\tau$, define the predicted probability of no second report during the window as

$$
R_\tau(s,u)=\frac{S(s+\tau)}{S(s)} S(u-\tau).
$$

Before arrival the population keeps aging. After arrival the fresh law runs for the remaining time. When $u<\tau$ only the aging factor $S(s+u)/S(s)$ applies.

**Lean checks exactly where this prediction crosses the instant-reset value.** The sign follows from

$$
(1+s+\tau)(1+u-\tau)-(1+u)(1+s)=\tau(u-s-\tau).
$$

For $\tau>0$ and $u>\tau$, the second gap exceeds $u$ less often than under instant reset if $s<u-\tau$, equally often at the crossing, and more often if $s>u-\tau$. A delayed wave can promote a second event after an early first event because it restores the population partway through the probe.

### Testing the predicted sign in the simulator

With $\tau=2$ and $u=4$, the formula gives a crossing at first wait 2. We used disjoint groups on either side, $s\le1$ and $s>4$. The simulation uses asynchronous links without a scheduled reset. The control starts the second gap fully active. Each size has 16,000 fresh starts. The outcome is the fraction with $T_2>4$.

| Units | First wait | Included | Tree | Instant reset | Delayed formula averaged over observed first waits |
|---:|---|---:|---:|---:|---:|
| 255 | Early | 6,609 | .213 | .291 | .219 |
| 255 | Late | 4,627 | .316 | .289 | .387 |
| 1,023 | Early | 6,600 | .217 | .294 | .219 |
| 1,023 | Late | 4,661 | .322 | .304 | .386 |
| 4,095 | Early | 6,543 | .209 | .301 | .219 |
| 4,095 | Late | 4,738 | .335 | .289 | .387 |

The estimated sign changed in all three runs. At 1,023 units the late estimate is within two simulation standard errors of zero. The late fractions are systematically lower than the limiting formula. The simulation tests the direction of the contrast at a coarse partition. It does not locate the crossing at exactly 2 in a finite system.

For an experimental test, first calibrate the competition time scale and the propagation delay independently. Withhold later recordings. Choose several windows $u$ and ask whether increasing $u$ by one unit moves the crossing in the first wait by one unit with a common intercept $-\tau$. A fixed ratio of fitted exponents alone would not predict that displacement. This requires a credible instant-reset control or a calibrated fresh survival, repeated comparable preparations and a well-defined event detector. No such controlled data are supplied by the published Figure 9.

## What is established

- **Lean** checks the survival identity and derivative, the strict one-count integral inequality, the finite-mixture caveat, exponential moment and mean bounds, shell and mismatch inequalities, scale limits, and the delayed crossover conditional on its stated probability formula. The [proof file](../lean/Relay.lean) declares its inputs.
- **The mathematical argument above** supplies the graph construction, couplings, conditional hazard interpretation, traversal statistics and passage from those estimates to limiting processes. These steps are not all mechanised. The code does not prove the biology or establish priority.
- **Rust** simulates the local rules. Both trees use the same labelled degrees, microscopic rates and shared random draws up to the first report. The count comparison uses paired differences. The delayed comparison uses separate continuation and reset races. Error bars describe simulation sampling variation. The conditions are synthetic, and the two panels use different choices of $c$.

The distinction that matters for the physical interpretation is between the number of components, the time required for a change to reach them, and the duration over which an observer registers events. A low-dimensional clock can expose differences in propagation even when the first waiting law and all local degrees agree. Neither topology nor physical dimension is uniquely identified by these timing statistics.

## Reproduce

```sh
cargo test --locked --offline --release --example relay
cargo run --locked --offline --release --example relay
scripts/reproduce.sh
scripts/check-lean.sh
```

The last command requires the pinned Lean dependencies described in the [README](../README.md). All numerical work uses seeded synthetic inputs. The figure is generated from the saved output by [relay_plot.py](../scripts/relay_plot.py).
