# Would local clocks leave the same fluid equations?

This is a [conditional comparison between descriptions](relations.md). Spatial coordinates and the fluid time variable belong to the proposed record. No oscillator location or upstream timeline follows from them.

**One shear can conceal a spatially varying clock completely. A second shear with a different decay rate exposes it, provided both experience the same clock.** This gives a way to distinguish a change in the measurement from a change in fluid dynamics.

[Lean](../lean/ClockSlice.lean) · [Rust](../examples/clock_slice.rs) · [Data](../results/clock_slice.csv) · [Independent replay](../results/clock_slice_audit.txt)

The [conservation follow-up](clock-balance.md) shows how a changing slice density can balance the flux discrepancy found here.

## What the fluid model assumes

The [Alpöge–Buckmaster statement, lines 9–40](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/Challenge.lean#L9-L40) uses one real time variable shared by all spatial points. Space has three coordinates. The space of admissible velocity fields is infinite-dimensional. For instance, the transverse cosine shears below have arbitrarily many linearly independent Fourier harmonics. A projection from some richer system would have to explain why the fields on a common time slice obey both momentum balance and zero divergence.

Our [oscillator construction](beat-clock.md) supplies a candidate mechanism for clock slowing. It leaves open what an observer should call velocity. Here we test two explicit choices on fixed spatial coordinates. We do not assume the oscillators describe the fluid.

## A single clock

Write $u(t,x)$ for velocity. Let $t=\tau(s)$ be the time sampled at parameter $s$. For unchanged velocity and pressure values, the advection, viscous and pressure terms at the sampled instant are unchanged. The new momentum residual is

$$
(\tau'(s)-1)\partial_t u(\tau(s),x).
$$

Thus retaining that same right-hand side at a point with nonzero time derivative forces unit rate. This is the chain rule in `momentum` and `rigidity`. A full transformation of the equations can absorb a change of variables. The residual tests reuse of the original equations and fields.

## Different clocks at different points

Fix $s$, write $\tau(x)=\tau(s,x)$ and let $q(x)>0$ be a local velocity multiplier. For direct sampling set $q=1$. For time-rescaled increments along a fixed spatial sampling site we also test $q=\partial_s\tau$. A material trajectory passing through a spatially varying clock would involve an additional transport term. This is an Eulerian sampling model.

For an incompressible source field the exact discrepancy is

$$
\nabla\cdot [q(x)u(\tau(x),x)] =
u(\tau(x),x)\cdot\nabla q +
q\,\partial_t u(\tau(x),x)\cdot\nabla\tau.
$$

This is the combination of `divergence` and `scaled_divergence`. The derivative here is the partial time derivative, distinct from material acceleration. In the direct case a single flow can tolerate clock gradients perpendicular to its time derivative. To retain incompressibility despite a nonzero discrepancy, an extra velocity contribution must have precisely the opposite divergence. Changing pressure alone cannot alter the divergence of a specified velocity field.

## Two probes at one point

On the unit periodic box, choose distinct coordinate directions $i,j$, transverse phase centre $c$, and $m=2\pi n$ with positive integer $n$. Set

$$
u_k(t,x)= e^{-kt}\cos(m(x_j-c))e_i,\qquad k=\nu m^2.
$$

The field points along $i$ and varies only along $j$. Thus its divergence and advection vanish. With constant pressure the remaining equation is the scalar heat equation checked in `heat`. The reduction to the periodic solution is a written argument. The Lean theorem `crest` verifies the local data at $x_j=c$.

Divide the divergence of each measured field at the crest by its **source** amplitude $v_k=e^{-k\tau}$. Then

$$
D_k=\partial_i q-kq\partial_i\tau,\qquad
D_k-D_\ell=(\ell-k)q\partial_i\tau.
$$

The second equation eliminates the unknown multiplier gradient. For distinct rates and known positive $q$, it recovers the clock slope. If both divergences vanish then $\partial_i\tau=\partial_i q=0$. Repeating the test in all three directions rules out spatial variation for a clock required to preserve every such flow. For a fixed pair of flows the conclusion is local to the tested direction and point. The source amplitudes must be known or independently calibrated.

## A clock invisible to the first mode

Take $\nu=1/(2\pi)^2$, giving decay rates 1 and 4. In a neighbourhood of $s=1$ choose

$$
\tau(s,x)=-\log(e^{-s}+0.05\sin(2\pi x_i)),\qquad
q=\partial_s\tau=\frac{e^{-s}}{e^{-s}+0.05\sin(2\pi x_i)}.
$$

This clock is local in duration and has spatially varying initial offsets. The identity $q e^{-\tau}=e^{-s}$ makes the entire first measured field identical to the ordinary shear. For the second, $q e^{-4\tau}=e^{-s}(e^{-s}+0.05\sin(2\pi x_i))^3$ depends on the flow direction. At $s=1,x_i=0$ the first normalized divergence vanishes and the second is about 2.562.

Rust estimates the clock rate and spatial divergences by nested centred differences with step $10^{-4}$. Across 129 sites at $s=1$ the maximum absolute error in the reconstructed slope is below $6.3\times10^{-8}$. This is a synthetic consistency check. The cancellation starts from a deliberately chosen clock, without fitting fluid data.

## What remains open

A clock built from local participation might change when the probe changes. That would break the shared-clock premise of the two-probe comparison. For a single turbulent realization, the direct test is to measure the time offset and local multiplier independently of velocity, then compare the predicted divergence against the observed one. An independent measurement of any compensating flux is essential if the measured field remains incompressible.

The results concern a proposed observation map. They do not show that the collapsing profile uses local clocks or that the fluid equations fail in nature. We used the authors’ definitions as a reference, without importing their proof or verifying their certificate.

Run `cargo test --release --offline --example clock_slice`, `cargo run --release --offline --example clock_slice` and, with the Lean replay dependencies installed, `python3 scripts/replay-windows.py --slice`.
