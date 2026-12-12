# How many oscillators can reproduce a shrinking return time?

This is a [conditional comparison between descriptions](relations.md). Spatial coordinates and the fluid time variable belong to the proposed record. No oscillator location or upstream timeline follows from them.

**Main conclusion.** A recruitment rule that sees only the normalized vortex and can use only finitely many oscillator identities near each limiting shape cannot reproduce the proposed clock. This holds even with adaptive switching and arbitrary initial phases. The conclusion concerns a specific identification of two clocks. The Navier–Stokes equations do not make that identification.

[Finite-window proof](../lean/PrimeWindow.lean) · [Compactness obstruction](../lean/ClockObstruction.lean) · [Rust experiment](../examples/prime_window.rs) · [Numerical table](../results/prime_window.csv)

This extends the [prime-time model](prime-time.md) in a different direction. There the observation consists of residues at an integer tick. Here continuous phases determine the amount of time registered in an interval. We use the return scaling in [Alpöge and Buckmaster, equations (1.2)–(1.6)](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf) as a conditional test case. Section 4 uses the paper’s rate as an assumption. No fluid proof or numerical certificate is imported. The estimates here make no empirical claim about meditation or aging.

## 1. A precise bridge hypothesis

Measure underlying motion in the Alpöge–Buckmaster similarity coordinate $s=\log(T/(T-t))$. Let oscillator $p$ have fixed phase offset $\theta_p$ and angular velocity $\log p$, for distinct primes. We use the following gate and joint rate, with the active finite set $A(x)$ free to vary during a commit.

$$
g_p(x)=\frac{1+\cos(x\log p+\theta_p)}{2},\qquad
G(x)=\prod_{p\in A(x)}g_p(x),\qquad
D(x)=|A(x)|.
$$

There is a geometric realization. Represent each phase by an unoriented unit line at half the phase angle, and take squared overlap with a fixed reference line. A tensor product of these lines and of the references gives the joint overlap above. Choosing this readout and product composition is a physical hypothesis. Other ways of measuring a torus give other rates.

A fixed period $P>0$ in $s$ advances ordinary time by $T(1-e^{-P})e^{-s}$. Suppose on a sequence of late returns we demand only

$$
\int_s^{s+P}G(x)\,dx \le C e^{-s}
$$

with fixed $C>0$. Exact matching up to fixed calibration implies this. The integral is progress toward records. A positive fixed cost for completing a record would allow only finitely many completions over a finite total of progress. One return is not assumed to be one completed record. We assume no phase resets or time-dependent calibration, and integrable output.

## 2. An inequality on a single cycle, valid for every phase

Let $U_s$ be a finite pool containing every oscillator used during this window. Write $M_s=|U_s|$, $L_p=2\pi/\log p$, $H_s=M_s+\sum_{p\in U_s}L_p/P$ and $B=s+\log(P/C)$. Then

$$
\boxed{ B \le \log(4)\,H_s. }
$$

The log loss $\ell_p=-\log g_p$ is nonnegative and integrable. Its isolated infinities are immaterial to integration. The mean over one period is $\log 4$ by the integral of $\log|\sin|$. Cover a window by an integer number of periods starting at its left endpoint. The loss of each oscillator costs at most $(P+L_p)\log4$. Adding inactive factors only decreases the product. Jensen's inequality, or the tangent $\log z\le z-1$ applied to $z=e^B G$, gives the result.

[PrimeWindow.recruitment](../lean/PrimeWindow.lean) proves the single-window inequality, including the period calculation, null exceptional set and arbitrary phase offsets. Set $w_p=\log p/2$, $b_p=(\theta_p+\pi)/2$ in the Lean statement. The calculation works for general positive frequencies. It needs no mixing or independence.

For distinct primes $\sum_{p\in U_s}1/\log p=o(M_s)$ uniformly over the choice of the pool as its size grows. For any positive tolerance, the terms from sufficiently large primes are below it and there are only finitely many smaller primes. The window inequality first forces $M_s\to\infty$ since $L_p\le 2\pi/\log2$. It then yields the written corollary

$$
\liminf_{s\to\infty}\frac{M_s}{s}\ \ge\ \frac{1}{\log4}\simeq 0.72135
$$

along the tested returns. For nested recruitment, take $U_s=A(s+P)$, so the lower bound is for simultaneous membership at the end. With an arbitrary schedule this first bound concerns the union.

## 3. Can switching keep simultaneous participation small?

**Update.** [The duration bound](window-density.md) goes further. It improves the tail constant below from 2 to log 4, bounds the time spent at low count and exhibits a matching asymptotic exponent.

Let $D_*$ bound the number active at any instant in the window. For every $R\ge0$ the [concurrent theorem](../lean/PrimeWindow.lean) gives

$$
 B \le D_*R+\frac{1}{P}\sum_{p\in U_s}\int_s^{s+P}(\ell_p-R)_+\,dx .
$$

The next steps are on paper. In one full period the fraction with $\ell_p>r$ is $(2/\pi)\arcsin(e^{-r/2})\le e^{-r/2}$ for $r\ge0$, by convexity of arcsine. Integrating this tail from $R$ upward and applying the same period cover gives

$$
 B \le D_* R+2H_s e^{-R/2}.
$$

Take $D_*$ to be the actual maximum and assume $1\le D_*\le M_s$. The choice $R=2\log(H_s/D_*)$ gives

$$
\boxed{ B \le 2D_*[1+\log(H_s/D_*)]. }
$$

If the pool grows at most linearly in $s$, then $D_*$ must be at least a positive constant times $s$ on every sufficiently late tested window. Otherwise take a subsequence with $D_*/s\to0$ and use $x\log(1/x)\to0$. Keeping only one oscillator active would require $H_s\ge\exp(B/2-1)$.

**Why the pool proviso matters.** There really are one-at-a-time schedules that defeat an unconditional simultaneous count. For disjoint return windows use fresh pools of $M$ primes each, choosing only the smallest gate at each instant. Assign independent uniform initial phases once. For fixed $x$, the probability a gate is at most $y\in[0,1]$ is $(2/\pi)\arcsin\sqrt y\ge 2\sqrt y/\pi$. The expected minimum is at most $\int_0^1\exp(-2M\sqrt{y}/\pi)\,dy\le\pi^2/(2M^2)$. By integration, some deterministic phase choice has window mean at most this bound. Choose $M\ge\pi e^{B/2}/\sqrt{2}$ independently for each disjoint pool. All phases can be set at the outset. The selection mechanism has access to the whole pool. If that access counts as participation, the one-at-a-time convention no longer applies. This demonstrates the importance of specifying what a commit physically uses.

## 4. Why reading just the normalized shape fails

Let $K$ be compact, and let the visible state $z(s)$ eventually enter and stay in every neighborhood of $K$. Suppose the rule $A$ can access only a finite pool of identities in some neighborhood of each point of $K$. Different neighborhoods can have different pools. Compactness gives a finite subcover and thus one finite eventual pool. [PrimeWindow.compact_obstruction](../lean/ClockObstruction.lean) proves the resulting integrated gate eventually exceeds **every fixed multiple** of $e^{-s}$ on all length-$P$ windows. In fact it has a positive uniform lower bound.

For the [whole-space hypothesis (1.6)](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf), the normalized velocity $U$ approaches $W$ in $\dot H^1$ with error $O(e^{-\kappa s})$. The profile orbit stays in the continuous image of $[0,P]\times O(3)$ under phase selection and the isometric action on fields. This image is compact. Phase continuity follows from (1.3) by dominated convergence on the gradients. Rotations and reflections act continuously, for instance by approximating gradients by compactly supported continuous fields. These analytic inputs to the abstract Lean theorem are written arguments.

This excludes a particular state-only explanation of the slowdown. Sensing the **absolute shrinking scale**, retaining a history, accessing hidden variables, changing the joint rule, or allowing infinitely many identities arbitrarily close to one limiting shape can evade the hypotheses. Mere local boundedness of the number of active oscillators would not ensure a locally finite union of their identities.

## 5. Two orders of limits

For fixed $D$ the infinite-time arithmetic mean of the product of the first $D$ gates is $2^{-D}$. Expand each cosine in complex exponentials. Every nonconstant term has a nonzero frequency by unique factorization, so its average vanishes. The same answer holds for an ensemble mean over independent uniform phase offsets.

A fixed-length late window with increasing nested membership has a different typical exponential rate. Here is a written sharpness argument. Choose one infinite sequence of independent uniform offsets once. On window $[s_n,s_n+P]$ use the first $n$ primes, where the starts form any **preassigned deterministic sequence**. Write $m_n$ for the integral divided by $P$. Almost surely,

$$
 -\frac{\log m_n}{n}\longrightarrow \log4 .
$$

The deterministic period bound supplies the upper limit on this loss. For the other direction fix a finite cutoff $R$ and replace $\ell$ by $\min(\ell,R)$, defining the clipped value at zeros to be $R$. Its expectation increases to $\log4$ as $R$ increases. As a function of phase it is Lipschitz with constant at most $e^{R/2}$. At each fixed time the clipped losses are independent and in $[0,R]$. For a deviation $\epsilon>0$ the probability their average falls below its expectation by more than $\epsilon$ is at most $\exp(-2n\epsilon^2/R^2)$ by Hoeffding's inequality. The first $n$ angular velocities are at most $n\log 2$ by Bertrand's postulate. Thus an evenly spaced mesh of $O_{R,P,\epsilon}(n)$ points controls the loss average throughout each window to another $\epsilon$. Union-bound the mesh points and sum over $n$. The sum is finite. Borel–Cantelli gives the desired uniform lower bound on the clipped loss average eventually. Take countably many integer cutoffs and rational tolerances. Exponentiating and integrating proves the stated limit.

Hence for $s_n=n\log4$, the window mean can have the same **leading exponential rate** as $e^{-s_n}$. A version on consecutive windows $s_j=jP$ follows by the same proof for $n_j=\lceil jP/\log4\rceil$ since the error probabilities are still summable. Choosing a strictly larger linear slope ensures the upper budget eventually. Equality of exponents does not give a bounded relative error, exact equality of increments or a physical mechanism selecting the participants. With a retained oscillator, exact pointwise equality to a strictly positive smooth clock rate also fails at its recurring zeros.

![The sampled loss per available oscillator rises toward two bits for the joint product. Choosing one gate loses much less per available oscillator.](../results/prime_window.svg)

The plotted value is $-\log_2 m_n/n$. One bit of loss per available oscillator means a window mean of $2^{-n}$. Two bits mean $4^{-n}$. These are ratios of registered progress, with no inference of information erasure.

[prime_window.csv](../results/prime_window.csv) shows one reproducible phase sequence at $s_n=n\log4$, with nested fixed membership during each sampled interval. At 1,024 gates the measured negative log mean is about 1,302. Selecting only the smallest gate from exactly those phases gives about 12.2. The experiment uses log arithmetic and two midpoint grids. Their difference is a diagnostic, not a certified error bound.

```sh
cargo test --offline --locked --release --example prime_window
cargo run --offline --locked --release --example prime_window
```

The [independent replay](../results/prime_window_audit.txt) covers the 18 Lean statements and their dependencies. The tail estimate, switching construction, fluid application and typical-rate argument after the finite-window inequalities are written mathematics.

No step deduces an infinite physical substrate from the dimension of the time axis. The test starts with a proposed geometry, specifies how it produces a record and asks whether it can generate the observed timing.
