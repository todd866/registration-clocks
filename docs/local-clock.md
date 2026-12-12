# Competition and recovery on one network

**How many neighbours does a unit need for a power law to appear in the timing of the whole?** In this model, one needs a growing number, but they can be a vanishing fraction of the population. How those neighbours are connected matters again after the first event.

[Lean](../lean/LocalClock.lean) · [Axiom report](../results/axioms/LocalClock.txt) · [Rust](../examples/local_clock.rs) · [Numerical results](../results/local_clock.txt)

![A cycle with two neighbours deviates from power-law survival. When degree grows, the hypercube and the ring separate on the probability of a single report.](../results/local_clock.svg)

## What the observer counts

Start with all $N$ units active on a simple undirected $k$-regular graph, $k>0$. Use the same edges throughout. All clocks are independent Poisson clocks before thinning.

1. Each active unit polls a uniformly chosen neighbour at laboratory rate $c$. If the neighbour is active, the caller goes quiet.
2. Each active unit reports at laboratory rate $ac/N$. Count that report even if the measured sign does not change.
3. The first reporter begins a message. Every informed unit polls a uniform neighbour at laboratory rate one, even if it subsequently goes quiet. On first receipt the target becomes active and informed. Later copies do nothing.

Stop at the second report or the deadline. This requires one informed bit per unit and leaves the treatment of overlapping waves open. Time $t$ is laboratory duration multiplied by $c$. The loss process before a report is a variant of [immobile coalescence on graphs](../SOURCES.md#theoretical-context).

Let $S_N(t)$ be the probability of no report by $t$. Fix $a>0$ and take any sequence of such graphs with $N\to\infty$. Then

$$
\left[\text{for every fixed }t>0,\quad S_N(t)\to(1+t)^{-a}\right]
\quad\Longleftrightarrow\quad k\to\infty.
$$

This concerns fixed windows. It supplies no uniform relative error arbitrarily far out in the tail. A finite graph need not have the same first wait as another graph of the same degree.

## Why a bounded degree fails

Run competition without reports. The first firing on an undirected edge chooses a potential loser by an independent fair coin. After this firing at least one endpoint is quiet, so later firings there have no effect. A vertex that loses none of its incident coins stays active forever. Its probability of protection is $p=2^{-k}$. Nonadjacent vertices depend on disjoint coins. Adjacent vertices cannot both be protected. Hence the protected fraction $Z$ has variance at most $1/(4N)$.

With $X$ the active fraction on that path, the conditional survival is $\exp(-a\int_0^t X(s)\,ds)$. Since $X\ge Z$ and the exponential of negative exposure is 1-Lipschitz,

$$
S_N(t)\le e^{-atp}+\frac{at}{2\sqrt N}.
$$

If degree fails to diverge, some subsequence has $k\le K$. Take a fixed $t$ large enough that $t\,2^{-K}>\log(1+t)$. The upper limit along that subsequence is strictly below the proposed power law.

On a cycle the protected fraction tends to .25. More survive because a potential winner may have been silenced earlier. On the infinite line let $F(t)$ be survival against one branch. Its first edge fires at rate one. It can remove the root only if the coin selects the root and the adjacent vertex has survived its outer branch. Therefore $F(t)=1-\frac12\int_0^t e^{-s}F(s)\,ds$. Two independent branches give active probability $F(t)^2=\exp(e^{-t}-1)$, approaching $1/e$. The finite simulation checks this plateau separately from first-report survival.

## Why growing degree suffices

Write $W$ for adjacency divided by $k$ and $x_i$ for a live indicator. Give each vertex a rate-one proposal with a fresh uniform threshold. Silence a live vertex when the threshold falls below $(Wx)_i$. Compare with a second population $y$ using the same thresholds but deterministic loss hazard $q(t)=1/(1+t)$. Its sites are independent and live with probability $q(t)$, since $q'=-q^2$ and $q(0)=1$.

First imagine that the comparison copy also uses its own local averages. An edge with one disagreement and one common live endpoint can spread the disagreement in one direction and remove it in the other. The two rates are equal. The other configurations give nonpositive combined drift. The triangle inequality bounds the drift under shared site thresholds by the sum of these edge contributions. This is where symmetry enters.

Replacing $(Wy)_i$ by $q$ costs at most $|(Wy)_i-q|$ per site. Its mean is at most $1/(2\sqrt k)$ by the variance of a mean of independent indicators. Thus the expected fraction of disagreements grows at most at this rate. Comparing the mean of $y$ with $q$ gives

$$
\mathbb E|X(t)-q(t)|\le\frac{t}{2\sqrt k}+\frac{1}{2\sqrt N}.
$$

Thin common report proposals at rate $a$ using $X$ and $q$. The probability of any discrepancy on $[0,H]$ before recovery is at most $aH(H/(2\sqrt k)+1/(2\sqrt N))$. Integrating $aq$ gives $a\log(1+t)$, hence the claimed survival. No rapid mixing of the graph is required.

**Unequal interactions.** The same comparison works for any symmetric nonnegative matrix with zero diagonal and unit row sums. Replace $1/\sqrt k$ in the upper bound by $\sqrt{N^{-1}\sum_{ij}W_{ij}^2}$ using the variance of each weighted average and Cauchy–Schwarz. The degree equivalence above concerns equal weights. Connecting every pair can leave large weights on a few neighbours.

## What happens after a report?

Take even $k$, $N=2^k$, and $c=1/\sqrt N$. Each unit has the same budget of one contact per laboratory time unit. The laboratory time available per unit of competition grows like $\sqrt N$. Keep the second report suppressed while calculating its conditional survival.

**Hypercube.** Any vertex can be reached along a chosen path of at most $k$ edges. Each successive contact on that path waits an exponential time of mean $k$. The actual broadcast may arrive sooner. Bounding the exponential of the maximum by the sum over paths gives $\mathbb E\exp(U/(2k))\le N2^k$ for the laboratory completion time $U$. Jensen gives $\mathbb EU\le4k^2\log 2$. At completion, the expected quiet fraction is at most $c\mathbb EU$, since every quiet vertex must have lost activity after receipt. Compare with fresh competition begun at completion using the nonexpansion argument. The earlier part of the integral costs at most $ac\mathbb EU$, including the time shift relative to a fresh gap. Indeed, the two unmatched pieces have equal duration and intensities in $[0,a]$. The remaining discrepancy costs at most $aHc\mathbb EU$. The total tends to zero, uniformly in the state at the first report.

**Ring.** Connect the $k/2$ nearest units on each side. Unwrap the ring at the source and bound the span of informed sites until it covers the ring. At each extreme at most $k/2$ senders can extend the span, by at most $k/2$ per contact. Thus by $H$ the expected number of other recipients is at most $k^2H/(2c)$. Couple to a continuation with no recovery. A delivery adds at most one disagreement, and competition has nonpositive discrepancy drift. The probability of a report discrepancy is at most $aH^2k^2/(2cN)$, which also tends to zero.

Both errors vanish because $k^2 2^{-k/2}\to0$. Up to the second report, the cube approaches fresh renewal and the ring approaches Poisson arrivals in $\log(1+t)$. The [one-report formulas](relay.md#what-can-be-tested-by-counting-to-two) give distinct predictions using the same limiting first wait. With fixed positive $c$ the fast-broadcast argument no longer applies.

## Check against the controls

Synthetic estimates at $N=16{,}384$, $k=14$, $a=.76$, $H=6$, with 1,200 independent starts per graph. Only the first column counts zero reports. All other probabilities count exactly one.

| Network | Zero | Local recovery | Simulation SE | Instant reset | Recovery off |
|---|---:|---:|---:|---:|---:|
| Hypercube | .21053 | .22135 | .00297 | .22497 | .32803 |
| Ring | .21637 | .29961 | .00055 | .22576 | .33121 |

The ring minus cube difference is 7.83 percentage points with recovery and 0.32 without it. The change in this contrast is 7.51 points with simulation SE about 0.30 points. Both first waits still differ from the limiting .22789 zero-report probability. The predicted one-report limits are .22840 and .33702 respectively.

Rust samples the first report by integrated hazard. Complete the no-recovery path to the deadline, with total exposure $B$. The conditional zero and one probabilities are $e^{-B}$ and $Be^{-B}$. For local recovery, add to the latter the difference of conditional no-second-report probabilities with and without recovery after the sampled first report. Use zero correction if there was no first report. Memorylessness justifies resampling the future at the split. The reset control uses a fresh continuation. Standard errors are for these trial estimates. A separate test sums over the 256 pairs of activity and information masks for a four-unit ring by uniformisation.

**Verification boundary.** Lean checks the edge cancellation, comparison, protected-vertex invariant, variance and survival inequalities, degree equivalence given the two finite estimates, and the algebra of the propagation bounds. The stochastic construction, independence, generator-to-expectation steps and path estimates are mathematical arguments here. The simulation does not establish the limits or identify a biological mechanism. The test would require repeated preparations with a consistent event definition.
