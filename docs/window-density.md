# How long can a shrinking clock remain low-dimensional?

**A peak count misses the constraint.** Under a product of phase overlaps, a system matching exponentially shrinking recorded increments with a subexponentially growing oscillator pool has only a finite total amount of underlying motion at or below any fixed active count. It can nevertheless return to that low count infinitely often. We can bound how short those visits must become and construct schedules attaining the limiting exponent.

[Window bounds in Lean](../lean/WindowDensity.lean) · [Summability and the switch in Lean](../lean/SwitchWindow.lean) · [Rust](../examples/window_density.rs) · [Table](../results/window_density.csv) · [Replay](../results/window_density_audit.txt)

![For one, two and four active oscillators the measured exponents approach 1/3, 1/5 and 1/9 respectively.](../results/window_density.svg)

The [autonomous follow-up](beat-clock.md) replaces the switch schedule with relative phases.

## What the count means

Use the [prime-window model](prime-window.md). Oscillator $i$ has phase $2w_i x + 2b_i-\pi$, with $w_i>0$ and fixed $b_i$. For primes take $2w_i=\log p_i$. At each instant of underlying motion $x$, the set $A(x)$ contributes to the pending record. Define

$$
D(x)=|A(x)|,\qquad G(x)=\prod_{i\in A(x)} \sin^2(w_i x+b_i).
$$

A record advances by the integral of $G$. In a window $[s,s+P]$, $P>0$, assume

$$
\frac1P\int_s^{s+P}G(x)\,dx\le e^{-B},\qquad B\ge0.
$$

Write $U$ for any finite pool containing all participants in the window. Set

$$
H=\sum_{i\in U}\left(1+\frac{\pi}{Pw_i}\right),
\qquad f_d=\frac{|\{x\in[s,s+P]:D(x)\le d\}|}{P}.
$$

Here $|\cdot|$ on times means duration. $H$ charges each oscillator once plus a correction for how much of its period the window sees. It is a bound parameter, distinct from the instantaneous count $D$. Assume integrability of the rate and relevant counts or indicators. No lower bound on dwell time, phase independence, or nested participation is required.

## Main bounds

For $d\ge0$, Lean proves

$$
f_d\le (1+H\log4)\exp[-B/(2d+1)].
$$

For $0<d\le H$ a sharper version is

$$
\boxed{ f_d\le\min\left\{1,\exp\left(\frac{2d\log(H/d)+d\log4-B}{2d+1}\right)\right\}. }
$$

For $d=0$, the empty product equals one, so directly $f_0\le e^{-B}$. If $d>H$ the count constraint is automatic. For example, with $B=100$ and $H\le200$, the fraction with at most four active oscillators is below 0.000896. At least five must participate for over 99.91% of that window. The example is hypothetical. No such $H$ has been measured in a fluid.

For the window mean count $\bar D$, every $R\ge0$ gives

$$
 B\le R\bar D+H\log4\,e^{-R/2}.
$$

Thus if $H\le K B$ for a fixed $K$, choose a fixed positive $R$ large enough that $K\log4\,e^{-R/2}\le1/2$. The **average** active count must be at least $B/(2R)$. Brief high peaks alone cannot supply this slowdown if the system spends a fixed positive fraction of each late window below a fixed count.

### Proof

The log loss $\ell(y)=-2\log|\sin y|$ is integrable on a period, with mean $\log 4$. Values at zeros are irrelevant to the integral. Clip off the first $R$ units and set $a=e^{-R/2}$. On $[0,\pi/2]$, concavity gives $\sin(ay)\ge a\sin y$, so $(\ell(ay)-R)_+\le\ell(y)$ almost everywhere. Beyond $a\pi/2$ through $\pi/2$ the excess vanishes. Reflection and a change of variables give

$$
\int_0^\pi(\ell(y)-R)_+\,dy\le \pi\log4\,e^{-R/2}.
$$

Cover each transformed window by whole periods. This yields the total excess bound $PH\log4\, e^{-R/2}$ across the pool. It improves the constant 2 in the earlier [tail calculation](prime-window.md#3-can-switching-keep-simultaneous-participation-small).

The tangent inequality $1+\log z\le z$ with $z=e^T G(x)$ bounds the positive part of $1+T-RD(x)$ by $e^T G(x)$ plus the pool excess. Consequently

$$
 (1+T-dR) f_d \le e^{T-B}+H\log4\,e^{-R/2}.
$$

Take $T=2dt$, $R=2t$, $t=B/(2d+1)$ for the first bound. For the sharper one set $L=\log(H/d)$, $t=(B+L-d\log4)/(2d+1)$, $T=2dt+d\log4$ and $R=2t$. If $t<0$, the displayed sharper bound reduces to one. The mean-count inequality follows by integrating the unclipped left side with $T=B$. See the Lean statements `period_tail`, `deficit`, `low_time`, `low_fraction` and `participation`. Lean's `poolTime` is $PH$.

## An infinite sequence of returns

The [similarity coordinate in Alpöge and Buckmaster, (1.2)–(1.6)](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf) gives a normalized physical time increment $(1-e^{-P})e^{-nP}$ on the $n$th cycle with terminal time one. Since $1-e^{-P}\le P$, matching those increments permits $B_n=nP$.

By `finite_low_time`, if $P(1+H_n\log4)\le C e^{rn}$ with $r<P/(2d+1)$, then

$$
\sum_{n=0}^\infty P f_{d,n}<\infty .
$$

For any fixed positive $P$ the prime frequencies have $w_i\ge(\log 2)/2$. Subexponential growth of the number of distinct primes used per window therefore suffices for every fixed $d$. This corollary follows by choosing $r$ between zero and the displayed threshold. Small counts can recur on intervals whose lengths have a finite sum. The theorem does not imply pointwise divergence of $D(x)$.

**Application to a shape-based rule.** Suppose the normalized flow repeatedly spends a positive duration bounded below in a neighborhood where the count stays bounded. The sum would diverge. Under the stated pool growth this excludes such a rule even if the identities there vary without bound over different visits. In particular, a continuous periodic limiting shape in a co-moving frame with uniform-on-cycle convergence has recurring neighborhoods of that kind wherever the count is locally bounded. This is a conditional argument about a proposed physical readout. The fluid equations do not prescribe this readout.

## Why the exponent cannot be improved in general

Fix an integer $d\ge1$ and take $P=0.36$ as an illustrative window. The following one-switch family has only $O(B)$ available oscillators. For large $B$ it matches $M=P e^{-B}$ exactly.

1. Use $d$ distinct primes with their gate zeros aligned at the start. For local elapsed motion $x$, the rate is $L(x)=\prod_{i=1}^d\sin^2(w_i x)\le Kx^{2d}$ with $K=\prod w_i^2$. Use this set until the switch.
2. Afterwards use $n$ disjoint pairs of other consecutive primes. Give each pair gates $\cos^2(u x)$ and $\sin^2(v x)$ with half-log frequencies. [Bertrand's bound](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Bertrand.html#Nat.exists_prime_lt_and_le_two_mul) gives $|v-u|P\le P\log2/2<1/5$. The product-to-sum identity bounds each pair's rate by $((1+1/5)/2)^2=9/25$. Choose $n$ large enough that $2n>d$ and $P(9/25)^n\le M/2$. This requires only linearly many pairs.
3. At the trial cut $h=(M/(2K))^{1/(2d+1)}$, the first interval costs at most $M/2$. At a cut of $P$ the aligned set alone yields a fixed positive integral, eventually exceeding $M$. Continuity therefore gives a cut $t\in[h,P]$ with exactly the desired integral.

Hence $f_d=t/P\ge c_d e^{-B/(2d+1)}$ for fixed initial primes. Together with the first upper bound, $\log H=O(\log B)$ gives

$$
\lim_{B\to\infty}\frac{-\log f_d}{B}=\frac1{2d+1}.
$$

The Lean results `pair_bound`, `pairs_bound`, `aligned_bound` and `exact_switch` verify the trigonometric estimate, products and intermediate-value argument given the phase, budget and reachability conditions. Choosing primes and taking the asymptotic limit are written arguments.

### One infinite trajectory can have infinitely many low-count visits

For successive windows allocate separate fresh blocks of consecutive primes of size $O(1+n)$ to window $n$. All phase offsets can be set **once at the outset** to give the prescribed local phases on the designated window. The first $d$ primes of each block serve as aligned gates. Their product has a uniformly positive integral over the full window by the [finite-pool bound](prime-window.md#2-an-inequality-on-a-single-cycle-valid-for-every-phase) with fixed $d$ and a common positive lower frequency. Thus all sufficiently late targets are reachable. For early windows one may start with the empty product and then use enough pairs. The low-count interval in every late window has positive length.

The highest prime index used through window $n$ is $O((1+n)^2)$. Iterating Bertrand's bound gives $\log p_j\le j\log2$, so $\log K_n=O_d(\log(1+n))$ at late times. The switch construction retains the limiting exponent along this trajectory. This extension is a written existence argument. A preassigned schedule uses the underlying coordinate, so it does not explain how an autonomous system would learn the schedule.

## Numerical and proof checks

The Rust experiment independently initializes each row, uses a stronger late budget $e^{-30}M$, and numerically solves for the cut using the early integral alone. The second integral is added in the reported progress ratio. The solver integrates on a rescaled unit interval so that even a duration fraction below $10^{-70}$ is resolved. Its values are floating-point diagnostics. The existence proof uses both integrals.

```sh
cargo test --offline --locked --release --example window_density
cargo run --offline --locked --release --example window_density
# After the pinned Mathlib setup, with leanexport and nanoda_bin on PATH
python3 scripts/replay-windows.py
```

The [replay transcript](../results/window_density_audit.txt) covers 16 prerequisite and 16 new theorems. The independent checker also has to reject an altered proof. The [full project commands](../README.md#try-it) run the other Lean and numerical checks.
