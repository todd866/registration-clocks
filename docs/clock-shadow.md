# When a smooth system gives a sharp corner

Two instruments record a smooth trajectory. From those readings, ask for the largest value of a score compatible with the data. **That upper bound can have a corner at an instant when the actual score and both instruments are perfectly smooth.** The example works in any real Hilbert space with two orthogonal directions, including an infinite-dimensional one.

The same model gives a way to check the explanation. Under the dynamics below, one more sample of one instrument reconstructs the actual score. With only a single instrument, three readings suffice and two can fail at every choice of spacing.

[Lean proofs](../lean/ClockShadow.lean) · [Axiom report](../results/axioms/ClockShadow.txt) · [Rust calculation](../examples/clock_shadow.rs) · [Tables](../results/clock_shadow.txt)

![A corner in the estimated upper bound and a smooth actual trajectory. In a separate sign ensemble the readings concentrate while the gap to the bound grows.](../results/clock_shadow.svg)

## 1. Which operation creates the corner?

Let $u,v$ be vectors in a real inner product space. Define total activity $Q$ and a score $F$ with maximum $C$ by

$$
Q=\|u\|^2+\|v\|^2,\qquad F=C-Q.
$$

Both the score and the following instrument readings are smooth, even at zero.

$$
x=\|u\|^2-\|v\|^2,\qquad y=2\langle u,v\rangle.
$$

If those two readings are all we keep, how large can $F$ be? Write $r=\sqrt{x^2+y^2}$. The Gram determinant gives

$$
Q^2-r^2=4\big(\|u\|^2\|v\|^2-\langle u,v\rangle^2\big)\ge0.
$$

Thus $Q\ge r$. For **every** pair $(x,y)$ choose $u=a e,\ v=b e$ on a common unit direction, with $a^2=(r+x)/2$, $b^2=(r-x)/2$ and signs chosen so $2ab=y$. These states attain the bound. Lean proves the maximum over the full set of compatible states,

$$
F_{\max}(x,y)=C-\sqrt{x^2+y^2}.
$$

On $y=0$ the slope changes from $+1$ to $-1$ at the origin. The maximum value $C$ is preserved. The construction explains how a quadratic loss becomes a linear radial loss. The coordinates also scale quadratically, and the maximisation selects the least energy at each reading.

This distinction matters. On collinear pairs the formula is exact point by point. In general it is an upper bound. At $(x,y)=(0,0)$ the zero pair and any two orthogonal vectors of equal length look alike. Their totals can differ without bound. No formula in these two readings alone can return the actual score for all states.

**Control.** Keep $(\|u\|^2,\|v\|^2)$ instead. The same smooth score now factors exactly as $C-p-q$, smooth on the whole measurement plane. The number of retained coordinates is identical. A universal claim that every reduction to two dimensions creates a corner fails this test.

## 2. A singularity in measured time

Let the first vector move at constant velocity $v$, so the state at time $s$ is $(u+s v,v)$. This specifies an evolution law. Choose orthogonal unit vectors $u,v$. Lean proves

$$
(x(s),y(s))=(s^2,2s),\qquad
F(s)=C-2-s^2,\qquad
F_{\max}(s)=C-|s|\sqrt{s^2+4}.
$$

The bound has left and right derivatives $+2$ and $-2$ at zero. The actual score has derivative zero. The corner appears when we recompute the best compatible score independently at every instant. The states achieving that bound need not belong to one dynamical history.

Time supplies the missing constraint. For **any** pair, $y(s+h)-y(s)=2h\|v\|^2$. With a known nonzero lag,

$$
Q(s)=x(s)+\frac{y(s+h)-y(s)}{h}.
$$

The right side is linear in three observed numbers. It recovers the smooth score through the crossing, using the same instruments. If each reading has absolute error at most $\epsilon$ and $h>0$, the total has error at most $\epsilon(1+2/h)$.

### A single scalar time series

With only $x$, the history is $x(s)=x(0)+s y(0)+s^2\|v\|^2$. Hence

$$
Q(0)=x(0)+\frac{x(2h)-2x(h)+x(0)}{h^2}.
$$

**Why is the third reading necessary?** For any lag $h>0$, take orthogonal unit vectors $e,f$. One preparation uses $u=f-he/2,\ v=e$. The other uses $u=he/2,\ v=0$. Both return $h^2/4$ at times zero and $h$. Their initial totals differ by exactly two. At $2h$ the readings differ by $2h^2$.

The error bound now grows as $\epsilon(1+4/h^2)$. Rust tests all eight corners of the error box. At $\epsilon=.001$ and $h=.25$, the worst errors are .009 with both channels and .065 with the scalar trace. At $h=.01$ the scalar error reaches 40.001. Exact identifiability alone says little about the precision of a short interval.

**An independent check.** Use the first three readings to predict a fourth, $x(3h)=3x(2h)-3x(h)+x(0)$. An absolute residual exceeding $8\epsilon$ rules out the specified motion and error budget together. A common rotation of both vectors instead preserves both readings. Waiting longer under that evolution need never resolve a collision.

## 3. Concentration can make the error larger

Give mode $i$ positive weight $w_i$, with $\sum_i w_i=1$. Choose $u_i=\sqrt{w_i/2}$ and $v_i=\sigma_i u_i$ for independent fair signs. Then $Q=1$ and $x=0$ for every preparation. The remaining reading is $y=\sum_i w_i\sigma_i$.

$$
\mathbb E r^2=\sum_i w_i^2,\qquad
\Pr(r\ge\delta)\le\frac{\sum_i w_i^2}{\delta^2},\qquad
\mathbb E(F_{\max}-F)\ge1-\sqrt{\sum_i w_i^2}.
$$

At equal weights the root mean square distance to the corner is $1/\sqrt n$. As more modes contribute, the record concentrates at the value also produced by a completely inactive system. Meanwhile the average gap from the upper envelope approaches one. This is a failure of substituting an extremum for a typical state. If the observer already knows this ensemble has fixed total one, that prior alone gives the correct score.

All weights can be strictly positive without this concentration. Assign half the weight to one mode and share the rest uniformly. Now the second moment tends to $1/4$ and the mean gap stays at $1/2$. The weights here describe contributions to a readout. The [local network model](local-clock.md) treats weights on physical interactions separately.

## 4. A timing prediction for the renewal model

For a concrete link to the [competition clock](competition.md), prepare the system at time $s$ and set its report-to-competition ratio to $a_0+Q(s)$. Hold that parameter fixed during a fresh waiting experiment of length $H$. The limiting first-report survival is

$$
S(H\mid s)=(1+H)^{-a_0-Q(s)}.
$$

This calibration is an extra hypothesis. The preparation time $s$ and the subsequent waiting window $H$ are distinct. The sharp upper bound on survival from the current readings uses $r(s)$ in place of $Q(s)$. At the crossing, the two predictions differ by a factor $(1+H)^2$, or **49** for $H=6$. At positive $H$, taking log survival and dividing by $\log(1+H)$ gives the score above with $C=-a_0$.

A separate experiment sums the sign ensemble exactly by binomial multiplicity up to floating point rounding. At $a_0=.76$ and $H=6$, the true survival for unit total is 3.256% in every row.

| Modes | Weighting | RMS distance to corner | Mean score gap | Mean upper survival |
|---:|---|---:|---:|---:|
| 4 | Equal | .5000 | .6250 | 13.26% |
| 64 | Equal | .1250 | .9007 | 18.98% |
| 16,384 | Equal | .0078 | .9938 | 22.52% |
| 16,384 | Half on one mode | .5000 | .5000 | 8.61% |

The delayed estimate recovers unit total to rounding error. These are synthetic predictions. A timing experiment would need a calibrated preparation, repeated fresh starts, and a way to obtain $x$ or $(x,y)$ independently of the survival being predicted. For example, use selective probes with separate rate increments $\|u+s v\|^2$ and $\|v\|^2$. With the same window and baseline in each pair of preparations, their survival probabilities give

$$
x(s)=\frac{\log S_v(H)-\log S_{u+s v}(H)}{\log(1+H)}.
$$

Lean checks that three such contrasts predict the pooled survival at the initial preparation, with a calibrated pooled baseline. A positive common multiplicative factor on the paired probabilities cancels in this contrast. The three-sample requirement applies when only the contrasts are retained. If both absolute probabilities and their common baseline are known, their logarithms already determine the total at one instant. The error bounds concern readings after transformation. Small or zero empirical survival estimates require separate statistical treatment. The published EEG exponents do not supply these measurements.

## 5. What this establishes about dimension

The [9/4 fold calculation](https://github.com/todd866/nine-fourths/blob/705ceb7c410b2b4b016e8172bbf8ba6440758086/lean/mathlib/Unification/ShadowFold.lean) concerns the probability mass near an extreme of a projected signal. Here the singular object is a maximum over states with the same readings. Along a single active axis $x=z^2$, the interval $0\le x\le\delta$ pulls back to $|z|\le\sqrt\delta$. The same quadratic scaling permits an edge pile-up and a linear corner, but the probability and the maximum answer different questions. The constant $C$ is arbitrary. This calculation supplies no derivation of the exponent $9/4$.

The question from [42](https://github.com/todd866/42) is which properties of the whole survive a given measurement. The total fails that test at one instant, passes with the specified delay, and still leaves much of the state unknown.

**A useful limit on the interpretation.** Lean also proves that for every pair in an arbitrary real inner product space, two vectors in an ordinary plane reproduce the entire history of $x,y,Q$ under this evolution. Their three inner products suffice. Even perfect observations at every time cannot establish the ambient dimension. A dimension claim needs additional independent responses, such as the [preparation and probe test](competition.md#a-dimension-bound-with-explicit-assumptions). This example demonstrates a projection-induced loss of differentiability. It does not settle any physical blow-up problem.

The [delay experiment](timing-echo.md) tests what happens when a single controller must answer *different* challenges after preparation. The same passive history then coexists with arbitrarily many independent responses in the model.

## Verification

- **Lean** checks smoothness, attainment, nondifferentiability in the plane and along the history, both reconstruction identities, the two-sample collision, deterministic error bounds, finite weighted sign averages, survival ordering, the selective timing identity, the fourth-sample test and planar reproduction of the whole history. The sign average is a recursion over independent choices. The component construction, interpretation and proposed measurements are explained above.
- **Rust** computes multiplicities from the central binomial weight outwards. Tests compare exhaustive sign enumeration through nine modes, exercise collisions and verify worst-case errors. Run `cargo run --locked --offline --release --example clock_shadow`. The reference figure is generated by `scripts/clock_shadow_plot.py`.
