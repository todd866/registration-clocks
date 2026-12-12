# Can a clock remember which delay was used?

Prepare the same signal at different delays. Let a blinded experimenter choose a second delay and the sign of a pulse **after** preparation. Each repetition returns one bit. Was there a report before the deadline?

The [earlier example](clock-shadow.md) admits a planar explanation of any single history. Here all preparations give the *same* passive history. The family of responses to later challenges requires increasing memory under explicit assumptions. The experiment also separates the number of measurable directions from the speed at which a singularity can appear.

[Lean](../lean/TimingEcho.lean) · [Axiom report](../results/axioms/TimingEcho.txt) · [Rust](../examples/timing_echo.rs) · [Synthetic results](../results/timing_echo.txt) · [Continuous memory test](#5-a-finite-test-against-a-continuous-controller)

![Twelve distinct returns and a repeating three-mode control. The return narrows with increasing bandwidth and stays broad when frequency is bounded.](../results/timing_echo.svg)

The heat maps use observed differences in quiet proportions, with colours clipped at zero and 40 percentage points. The curves below them are analytic return amplitudes.

## 1. Three different claims about memory

| Question | What the synthetic data support | What the model must assume |
|---|---|---|
| How many discrete states must be available at the time of the challenge? | At least **12** for the main delay table. | A distribution over states carries all preparation information. The future depends only on that state and the challenge. |
| How many directions must a quadratic response model retain? | At least **12** in a common real inner product representation. | The two pulse signs give opposite displacements from the same state with a common reporting rule. |
| Can one or two real coordinates encode continuously adjustable preparations? | The separate cube experiment excludes both under a stated regularity bound. | A continuous common encoder, no preparation information through other channels and a bound on how quickly the contrasts change. |

Each statistical statement uses a per-experiment 95% confidence guarantee under the sampling assumptions below. These are tests on simulated records. The model gives a proposed intervention for the renewal-clock question in [Poudel, Sailza & Grigolini](https://doi.org/10.3389/fnetp.2026.1948000). The published recordings do not contain these challenges.

**The loophole.** One real number can store an integer delay $i$. A smooth decoder can even match all integer comparisons using $(\sin(\pi(i-j))/(\pi(i-j)))^2$, extended by one at equality. Twelve distinguishable settings alone establish no lower bound of twelve real coordinates. This is why the last test varies amplitudes continuously.

## 2. Same passive history, different returns

Take the unit pulses $e_i$ of the real Hilbert space $\ell^2(\mathbb Z)$. A shift for $i$ steps maps $e_0$ to $e_i$. Use $i\ge0$ and reserve a fixed orthogonal reference $v=e_{-1}$. A separate passive run of the [smooth shear](clock-shadow.md#2-a-singularity-in-measured-time) gives, for **every** preparation,

$$
(x(s),y(s),Q(s))=(s^2,2s,2+s^2).
$$

The corner of the inferred upper bound is identical too. A passive run cannot identify $i$. Start the challenge from the prepared state at $s=0$ on a fresh repetition. The reference stays fixed and contributes one unit of activity. Reverse the signal by reflection, advance by $j$ steps and add or subtract the original pulse at the origin. The translated pulse is now $e_{j-i}$. The overlap at the origin is one precisely when the two delays match. This construction uses a common shift and a common reversal for all trials.

For arbitrary prepared and probe vectors $u,w$, the equivalent measurement in preparation coordinates is

$$
p_\pm=(1+H)^{-(a_0+1+\|u\pm w\|^2)},\qquad
G=\frac{\log p_- - \log p_+}{4\log(1+H)}=\langle u,w\rangle .
$$

Here $p_\pm$ is the probability of *no* report by $H$ after the signed pulse. We use the limiting [competition law](local-clock.md) and assume that the pulse sets the indicated rate parameter for the whole waiting window. The sign reversal removes both squared norms and any common positive multiplicative factor in the two probabilities. Rust samples the resulting Bernoulli outcomes directly. It does not simulate microscopic competition on each start.

For $H=.25$ and $a_0=.76$ the population probabilities are

| Challenge | Minus | Plus | Raw difference | $G$ |
|---|---:|---:|---:|---:|
| Matched | .67521 | .27657 | .39864 | 1 |
| Unmatched | .43213 | .43213 | 0 |

On a complete grid of $d$ distinct delays the log contrast matrix is the identity. Its mean squared value under a uniform random challenge is $1/d$. Every fixed-width factorisation of the **whole** infinite table fails on some finite subtable. Thus the typical reading can concentrate near zero while a targeted echo remains order one. On the exact countable model this proves a statement about all possible challenges. A laboratory experiment can only test a finite number.

## 3. Where the singularity enters

Rust realises a finite version with $M$ equally weighted rotating modes. A pulse distributes unit energy equally. Each mode accumulates phase, conjugation reverses it, and the second delay supplies the opposite phase. Only the residual phase difference enters the return. The real overlap at delay difference $t$ in units of a recurrence period is

$$
K_M(t)=\frac1M\sum_{k=0}^{M-1}\cos(2\pi k t).
$$

Every finite curve is smooth. The geometric series gives $K_M(j/M)=1$ when $M$ divides $j$ and zero otherwise. This proves the full grid result and explains why a three-mode device repeats every three challenges. In real coordinates the modes have sine and cosine components. The experiment certifies a lower bound on independent directions, without identifying the number of oscillators uniquely.

**Fixed period.** The highest frequency increases with $M$. Away from integer $t$,

$$
|K_M(t)|\le \frac{2}{M|e^{2\pi i t}-1|}.
$$

The pointwise limit equals one at integer delays and zero elsewhere. Lean proves discontinuity at zero. This is a bounded spike of zero width in the limit. It has no divergent amplitude or nonzero impulse mass. No finite system is discontinuous.

**Bounded frequency.** Instead use laboratory lag $s$ and angular frequencies $2\pi k/M$. The period is now $M$. The same grid of independent returns appears at integer laboratory delays. Lean proves a uniform bound

$$
|K_M(s/M)-K_M(t/M)|\le 2\pi |s-t|.
$$

The curves converge by Riemann sums to $\sin(2\pi s)/(2\pi s)$ with value one at zero. More directions remain available, but measuring the complete grid takes longer. In general, if a scalar return has Lipschitz bound $L$, equals one at zero and falls to at most $\eta<1$ by one grid spacing, $d$ equally spaced delays need a total span $T$ satisfying

$$
(d-1)(1-\eta)\le L T.
$$

A concrete prediction follows. At fixed speed and observation duration, distinguishable delays cannot proliferate with a fixed contrast margin. A narrow peak should be checked against the actual time base and bandwidth. The earlier [corner](clock-shadow.md) arises from maximising over states at a fixed finite dimension. Here a discontinuity appears only in a nonuniform limit. These are different mechanisms for an apparent singularity.

## 4. What the delay counts establish

Choose preparation delay $i$ independently of the later challenge $(j,\pm)$. Do not reveal preparation timestamps, settings or random seeds to the decoder. Include trials with no event. Each cell needs a fixed number $n$ of independent fresh starts per sign at a common deadline. Replicates from one serially dependent recording do not meet this assumption.

### Two matrices from the same counts

If a memory can take $m$ discrete values, let $A_{ik}$ be the probability of state $k$ after preparation $i$, and $B^\pm_{kj}$ the quiet probability given state and challenge. Then $P_- - P_+=A(B^- - B^+)$ has rank at most $m$. A separate shared variable that correlates preparation and decoding must be included in the memory or excluded by design. This is related to [prepare-and-measure dimension witnesses](https://arxiv.org/abs/1311.1525).

For a common real quadratic model, $G_{ij}=\langle u_i,w_j\rangle$ factors through the vector dimension. This argument uses **log** contrasts. The discrete-state bound uses **raw** contrasts. Taking logs of a mixture does not preserve its rank. Neither argument excludes arbitrary nonlinear coding of finitely many labels.

### A simultaneous error bound

There are $B=2d^2$ probabilities. Choose the least integer $k$ with $2^k\ge40B$ and the least integer $r$ with $2r^2\ge kn$. The [Hoeffding and union bounds](https://cs229.stanford.edu/main_notes.pdf#page=127) give

$$
\Pr(\text{any count differs from its expectation by more than }r)
\le 2B\exp(-2r^2/n)\le .05 .
$$

The same event protects all prefixes and both tests on that grid. No independence across different cells is needed for the union bound. Use the guarantee separately for each experiment. Selecting the deadline, trying more preparations or stopping adaptively requires its own error control.

Rust tests leading square submatrices. On each row, a lower bound $D$ for the absolute diagonal difference is the observed absolute count difference minus $2r$, clipped at zero. Let $W$ sum the off-diagonal absolute differences, each increased by $2r$. If $D>W$ in every row, the raw matrix is strictly diagonally dominant and invertible.

For the log matrix, bound both expected diagonal counts above by $U$ and all expected off-diagonal counts below by $L$ within the row. Require strictly positive lower bounds throughout. Since $\min(x,y)|\log x-\log y|\le |x-y|\le\max(x,y)|\log x-\log y|$, the integer comparison $LD>UW$ suffices. Scaling by $4\log(1+H)$ does not change rank. The implementation reports the largest certified prefix. Zero means inconclusive.

| Synthetic grid | Starts per sign per cell | Discrete states, lower bound | Quadratic directions, lower bound |
|---|---:|---:|---:|
| Twelve modes | 200,000 | 12 | 12 |
| Three modes, same twelve delays | 200,000 | 3 | 3 |
| Second pulse off | 200,000 | Inconclusive | Inconclusive |
| Twelve modes, fewer starts | 1,000 | 2 | 1 |

The main grid alone uses 57.6 million simulated starts. This conservative certificate is a benchmark. It has limited power at modest sample sizes. A failed test supplies no upper bound on memory.

## 5. A finite test against a continuous controller

### Why use pulse trains?

Prepare a superposition $u=\sum_{i=0}^{d-1}a_i e_i$ by changing the amplitudes of successive pulses. Query delay $j$ on a fresh repetition. The vector of normalised log contrasts is exactly $a$. If an encoder into $\mathbb R^m$ and a decoder reproduce these responses near an interior preparation and both are differentiable there, their derivative product must be the $d$-dimensional identity. Lean proves $m\ge d$, including the chain rule step. This is an exact statement about a neighbourhood, so a finite table alone does not establish it.

### Testing three coordinates with noisy counts

Here is a separate, finite experiment that also covers continuous encoders with no assumed derivatives.

1. Vary three pulse amplitudes $a=(a_1,a_2,a_3)$ on the boundary of $[-1/2,1/2]^3$. A fourth, unqueried pulse has amplitude $\sqrt{1-\|a\|_2^2}$. It keeps the signal energy at one. With twelve modes the four distinct integer delays are mutually orthogonal in the real signal space. Every preparation therefore has the same passive history.
2. Use the five levels $-1/2,-1/4,0,1/4,1/2$ on each axis. This gives $5^3-3^3=98$ boundary settings. Choose the query independently after preparation. Collect both signs for all three probes at every setting.
3. For each of the six faces, examine the 25 readings of its corresponding coordinate. Require the correct sign and a strict margin greater than $1/4$ in the normalised log contrast. At edges or corners more than one coordinate is tested.

The null model passes all preparation dependence through a common continuous state encoder on the boundary. Assume **each true contrast changes by at most twice the maximum coordinate change** between preparations on the same face. The synthetic response $G_i(a)=a_i$ satisfies this with constant one. The bound of two is a restriction on competing models. It needs independent justification in any application.

Every point on a face is within $1/8$ in maximum-coordinate distance of a grid point on that face. The margin therefore enforces the correct strict sign everywhere on the face. Any pair $a,-a$ differs in the sign of at least one contrast. They cannot have the same encoded state. Yet a continuous encoder into the plane must identify some opposite points by [Borsuk–Ulam, Corollary 1.4](https://mtaylor.web.unc.edu/wp-content/uploads/sites/16915/2021/11/borsuk.pdf#page=1). To see why it applies, map a point $z$ of the unit sphere to $z/(2\|z\|_\infty)$ on the cube boundary. This continuous map preserves opposites. Padding any lower-dimensional state with zeros gives the same contradiction.

The lower bound is on the number of real parameters through which **all conditional responses** must factor. If the state is random, it is its preparation-dependent law that must admit such a summary. A real-valued random variable can have a law with many parameters. A controller allowed to read the input settings again, or to change the response arbitrarily rapidly between grid points, escapes this finite test.

### How Rust checks the margin

Use $H=1/4$ and the simultaneous radius above for $588$ count means. On a positive face let $A$ be the observed minus count and $B$ the plus count. Swap them on a negative face. Rust requires $B>r$ and $3(A-r)>4(B+r)$. This places the true ratio of low to high probabilities below $3/4$. The log ratio in the desired direction exceeds $1/4$ by $\log x\le x-1$. Normalising preserves this strict margin because $0<4\log(1.25)\le1$.

[All 150 comparisons passed](../results/timing_faces.txt) with 40,000 independent simulated starts per sign per setting and probe, or 23.52 million starts in total. The simultaneous radius was 548 counts. The test suite also removes the third response. The number passing falls to 100 and the certificate fails. This is a falsifiable restriction on the controller class. The numbers supply no measured lower bound for a person.

## 6. Reproduce or supply counts

From the repository root, the following commands need only Rust and the checked-in files.

```sh
cargo run --release --locked --offline --example timing_echo
cargo run --release --locked --offline --example timing_echo -- --counts results/timing_echo.csv
cargo run --release --locked --offline --example timing_echo -- --face-counts results/timing_faces.csv
```

- [Delay grid](../results/timing_echo.csv) and [repeating control](../results/timing_repeat.csv). Use a complete zero-based square grid of up to 256 delays. Each row records preparation index, probe index, quiet counts for the two signs and the common number of starts per sign. Use `--csv` followed by `echo`, `repeat`, `small` or `no_kick` to regenerate the respective synthetic table.
- [Boundary grid](../results/timing_faces.csv). Use `--faces` to regenerate it. The first three integers are **four times** the signal coordinates. The probe index is zero-based. Preserve the supplied header, all 294 distinct rows and a common positive number of starts per sign. Both readers limit denominators to $10^{15}$ to keep integer products within range.
- The CLI validates grid structure and counts. It cannot check experimental blinding, independence, calibration, the regularity bound or any external channel that might reveal the preparation. Predefine the grid and sample sizes. Analyse the complete data including quiet trials.

**Proof boundary.** [TimingEcho.lean](../lean/TimingEcho.lean) checks the shift and overlap identities, agreement of passive histories, exact recovery, the local smooth dimension theorem, rank and interval algebra, the geometric sum, discontinuous limit, fixed-speed bound and opposite-face sign separation. The Bernoulli tail inequality and Borsuk–Ulam are external mathematical inputs. The mesh covering argument, experimental interpretation and implementation are given here and in Rust. The numerical work supplies synthetic controls only. The model does not establish a physical infinity, identify the source of a physical blow-up or reproduce any participant's brain recordings.
