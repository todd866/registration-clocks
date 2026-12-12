# Can a different clock make collapse smooth?

This is a [conditional comparison between descriptions](relations.md). Spatial coordinates and the fluid time variable belong to the proposed record. No oscillator location or upstream timeline follows from them.

**A shared clock can keep the speed bounded while spatial gradients grow without bound.** For the exact rotating similarity profile described below, keeping velocity uniformly Lipschitz in space forces the clock to assign unlimited duration to the collapse. Allowing a clock at each position changes the conclusion. With bounded positive slice density and speed falling at least as fast as the core radius, the shrinking core cannot approach one common finite clock reading continuously.

[Conservation proof](../lean/ClockBalance.lean) · [Shared clock](../lean/ProfileClock.lean) · [Local clocks](../lean/LocalProfile.lean) · [Rust](../examples/clock_balance.rs) · [Data](../results/clock_balance.csv) · [Replay](../results/clock_balance_audit.txt)

![Conservation errors converge under refinement. Bounded speed and bounded speed divided by radius have different clock requirements.](../results/clock_balance.svg)

## 1. What the earlier divergence discrepancy means

The [two-mode test](clock-slice.md) measured the divergence of a rescaled flux. A nonzero value can be exactly balanced by a change in the density assigned to the observation slice. It does not by itself diagnose additional physics.

Let $t=\tau(a,x)$ be the source time sampled at observer time $a$, with $q=\partial_a\tau>0$. For any scalar density $\rho$ and flux $F$, evaluate all source fields on that graph. Define

$$
\rho_* = \rho-F\cdot\nabla_x\tau,\qquad F_*=q F.
$$

The Lean theorem `ClockBalance.transport` gives

$$
\partial_a\rho_*+\nabla_x\cdot F_*
=q\,[\partial_t\rho+\nabla_x\cdot F]_{t=\tau(a,x)}.
$$

The divergence inside the brackets holds source time fixed. On the left spatial derivatives hold observer time fixed. The proof takes matching mixed partials of the clock as an explicit hypothesis. This is a spacetime case of the classical [Piola transformation](https://arxiv.org/abs/1805.12365). There is no priority claim for that identity.

For a smooth unforced incompressible fluid of unit density and constant viscosity, use one row at a time. Here $E=|u|^2/2$, and $e_i$ is a coordinate vector.

| Balance | Source density | Source flux | Production |
|---|---|---|---|
| Mass | $1$ | $u$ | $0$ |
| Momentum, component $i$ | $u_i$ | $u_i u+p e_i-\nu\nabla u_i$ | $0$ |
| Kinetic energy | $E$ | $(E+p)u-\nu\nabla E$ | $-\nu\sum_i \lVert\nabla u_i\rVert^2$ |

These substitutions use the usual product rule. The formal theorem covers the transformation of a scalar law. The table applies it on paper. The transformed momentum and energy densities need not equal mass times measured velocity and its usual kinetic energy per unit mass.

For mass put $m=1-u\cdot\nabla_x\tau$. When $m>0$, the velocity given by mass flux divided by mass density is $V=q u/m$. This also follows from the trajectory chain rule $V=u(q+\nabla_x\tau\cdot V)$. The Lean lemma `material` checks the one-dimensional algebra. A zero of $m$ can make the trajectory time conversion singular even with $q>0$. The density $m$ describes a tilted slice. It need not be a change of molecular density.

**Consequence.** A regular clock transformation preserves the conservation residual up to its positive rate factor. To claim different dynamics one must specify which constitutive assumption, extra flux or measurement rule would make an independently observable difference.

## 2. Numerical control

Rust uses the exact shear $u=(e^{-t}\cos y,0,0)$, $\nu=1$, $p=0$, with $\tau=a+0.18a\sin x\cos y$. It computes centred differences at 768 sites in space and time per refinement. The control retains the source density while using the transformed flux and production. At the finest step, 0.00125, the maximum absolute residuals are

| Law | Source density retained | Corrected density |
|---|---:|---:|
| Mass | 0.1051 | 1.00 × 10⁻⁷ |
| Momentum along x | 0.1051 | 7.85 × 10⁻⁷ |
| Kinetic energy | 0.0232 | 1.73 × 10⁻⁶ |

Each step halving reduces the corrected error about fourfold. This is a consistency test on a smooth flow. The right panel of the chart is a separate analytic scaling example.

## 3. The endpoint question

Normalize the collapse time to 1. Write $s=-\log(1-t)$, $r=e^{-s/2}$, so $dt/ds=r^2$. An exact similarity field has $u(t,r y)=W(s,y)/r$. The [Alpöge–Buckmaster profile statement](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/Challenge.lean#L41-L54) includes a nonzero, smooth, decaying profile and rotation recurrence

$$
W(s+P,y)=R W(s,R^{-1}y).
$$

We isolate those hypotheses. The PDE and any numerical certificate play no role in this implication. The exact profile, its perturbations and any physical vortex are different objects. We have not transferred the result to their full constructed solution.

For a shared clock $a=A(s)$, define measured velocity by displacement per observer time. Then $A'(s)V(A(s),r y)=r W(s,y)$. If $V$ has a uniform spatial Lipschitz constant $L$, comparing two sites cancels the length scale,

$$
|W(s,y)-W(s,z)|\le L A'(s)|y-z|.
$$

Nonzero amplitude and decay give two sites with a positive contrast. Continuity preserves some contrast $c>0$ for an interval of width $\delta>0$. Rotation gives the same contrast on each return at the same separation $D$. Thus each disjoint interval consumes at least $c\delta/(LD)$ of observer time. [ProfileClock.obstruction](../lean/ProfileClock.lean) proves unbounded duration, even if nothing is known about the contrast between visits.

Bounded speed alone allows a finite endpoint. In the scalar example $t=1-(1-a)^2$ on $0<a<1$, source speed $1/r$ becomes exactly 2. The factor $2/r$ still diverges when that speed is divided by the core radius. Conversely a rate $dt/da\le K(1-t)$ keeps the gap at least $(1-t(0))e^{-Ka}$. The proofs `bounded_speed`, `gap_bound`, `no_endpoint` and `path_no_endpoint` in ClockBalance distinguish speed, fixed-site rates and rates along moving paths.

## 4. Allowing each position its own clock

Write $a=A_x(s)$ for the inverse clock at fixed $x$. Express $m$ and $|V|$ at the same event. The mass rule implies

$$
A'_x(s)\,m\,|V|=r\,|W(s,x/r)|.
$$

Assume each clock is differentiable with positive derivative. In every fixed similarity ball $|x|\le D r$, assume $0<m\le M_D$ and $|V|\le L_D r$, with constants uniform in $s$. The latter would follow from a uniformly Lipschitz recorded field vanishing at the centre at every observer time. It is stronger than a speed bound. Neither condition is part of the original fluid theorem.

[LocalProfile.local_obstruction](../lean/LocalProfile.lean) finds a fixed spatial site $x_n$ for each return interval $[s_n,s_n+\delta]$, with $s_n=s_0+nP$ and $|x_n|=B r(s_n)$. A site stays fixed throughout its interval, so this calculation needs no derivative along a moving probe. Its similarity coordinate grows by the factor $e^{z/2}$ at offset $z$. Joint continuity gives a short interval on which the amplitude there stays above $c>0$. Rotation repeats that interval in a bounded similarity ball. Consequently

$$
A_{x_n}(s_n+\delta)-A_{x_n}(s_n)\ge \frac{c\delta}{M_D L_D}>0.
$$

These intervals use different clocks and may overlap. They cannot be added as in the shared case. Both sequences of source events approach $(1,0)$. Their recorded times cannot converge to the same finite value by `LocalProfile.separated`. Therefore a continuous common finite extension at that event is impossible under the stated bounds.

This gives an alternative to claiming that all local clocks run forever. A finite shared endpoint requires some assumption to fail. Examples include an unbounded slice density, loss of the speed bound relative to radius, or a measurement law different from the transformed mass current. A spatial clock gradient of size $r$ can already change $m$ by order one when aligned with velocity of size $1/r$.

## 5. Link to the oscillator question

The [beat-clock construction](beat-clock.md) allows unlimited upstream motion and a bounded record. If its motion were identified with $s$ and the shared record with $A$, a differentiable positive-rate realization could not also preserve uniformly Lipschitz velocity for the exact recurrent field. The beat response can have zero rates, so that identification needs its own proof. A scalar clock supplies no independent evidence of the required spatial coupling.

The next physical discriminator is whether measured mass flux divided by measured slice density agrees with displacement per recorded time as resolution changes. Only an independently specified measurement protocol can distinguish a new physical law from a coordinate transformation.

Run `scripts/reproduce.sh` for the numerical checks and `python3 scripts/replay-windows.py --balance` with the replay dependencies installed for the Lean export, independent check and corrupted-proof control.
