# Can oscillators recruit one another without a schedule?

**A clock can start at full speed, accumulate less than one unit over unlimited motion, and agree exactly with a finite clock for as long as we choose to watch.** The finite clock eventually crosses every threshold. For each longer observation we may need a larger finite system.

This construction replaces the [previous timed switch](window-density.md) with a rule that sees only two phases at a time. The oscillators move independently. Participation changes through their relative phases. A global product combines the responses. The rule and the preparation are modelling assumptions.

![Registered time for one pair, four pairs and the infinite bank alongside oscillator counts](../results/beat_clock.svg)

The [assumption audit](relations.md) explains why autonomous recruitment still presupposes a shared parameter. The pair detector is local only in the sense that it reads two inputs. No spatial position is assigned to either oscillator.

## What the detector sees

Write the unobserved motion parameter as $t$. The phase of oscillator $j$ is $x_j+\omega_j t$ modulo $2\pi$. Replacing $t$ by $-t$ reverses that displacement. A pair consists of indices $2i,2i+1$, starting at $i=0$. For its current phases $a,b$ put

$$
g(a)=\frac{1+\cos a}{2},\qquad
r(a,b)=\max\{g(a)g(b),\min(1,1+4\cos(b-a))\}.
$$

When the phase vectors have nonnegative dot product the pair is idle and contributes 1. A negative dot product counts two participating oscillators. At or below $-1/4$ the pair must use the full product. In between, the response changes continuously. Each pair cycles back to idle. The detector receives neither the time nor the index of the pair.

Let $R_N$ be the product of the first $N$ responses. The infinite clock has instantaneous rate $R=\inf_N R_N$ and reading $C(T)=\int_0^T R(t)\,dt$. Its idle baseline is 1. Counts alone do not determine the rate. It depends on the phases too.

## Where the growing count comes from

Let $\Delta$ mean the second entry minus the first in each pair. We prepare

$$
|\Delta x_i|\le\pi/8,\qquad 9\pi\le(i+8)\Delta\omega_i\le10\pi.
$$

Pairs further out take longer to separate. The following inequalities in [BeatClock](../lean/BeatClock.lean) give two complementary observations.

* If $i+8\ge32T$, the pair stays idle over the entire interval $[0,T]$. Thus $N\ge32T$ suffices for exact agreement of rates and readings throughout that interval. This also makes the rate continuous along the motion.
* If $8t\le i+8\le12t$, the gap lies in $[5\pi/8,11\pi/8]$. Every pair in this moving interval contributes at most $2/3$ by [strong_pair](../lean/BeatBudget.lean). The interval grows in width even as individual pairs leave it.

For a prime realization use $\omega_j=\log p_j$ with distinct primes. For each fixed $i$ choose a sufficiently large unused prime $p$ and a new prime $q$ between $p\exp(9\pi/(i+8))$ and $p\exp(10\pi/(i+8))$. The [prime number theorem](https://ocw.mit.edu/courses/18-112-functions-of-a-complex-variable-fall-2008/92b945ce46edc1b1658882a700efd65b_lecture21_22.pdf) gives primes in this fixed-ratio interval for sufficiently large $p$ at each step. Unique factorization gives rational independence of the log frequencies. This existence argument is on paper. Lean takes the band as a hypothesis. Prime frequencies are one realization and the bound itself uses only the gaps.

## Why the clock cannot reach one

With $u=2/3$, [BeatClock.subunit](../lean/BeatBudget.lean) proves the following uniform estimate by bounding finite integrals.

| Motion interval | Upper bound on rate | Upper bound on total contribution |
|---|---|---|
| First $2/3$ | $1$ | $2/3$ |
| $[(8+k)/12,(9+k)/12]$, for $k=0,1,2,3$ | $u^{k+1}$ | At most $1/6$ across all four |
| $[1+n/4,1+(n+1)/4]$, for $n\ge0$ | $u^{4+n}$ | At most $4/27$ across the entire tail |

The second row uses pairs zero through $k$. The third uses the next $4+n$ integers strictly above $8t$ as values of $i+8$. Summing gives $C(T)\le53/54<1$ for every $T\ge0$. This bound is conservative. The number one depends on the specified units and detunings. Speeding up all frequencies by a common factor divides the total accumulated reading by that factor.

In contrast, [BeatLimit](../lean/BeatLimit.lean) proves that if all frequencies have a common positive lower bound then each fixed finite bank accumulates at least linearly for sufficiently large horizons. This includes the prime example. For a unit commit threshold the infinite clock never commits and every fixed finite bank eventually does. No single finite experiment decides the distinction without further assumptions.

## What a physical sensor would have to do

[BeatReturn](../lean/BeatReturn.lean) proves a common sequence of late returns. Every fixed finite set of phases approaches its original configuration along that sequence. Yet $R(0)=1$ and $R(t)\le\exp(3-t)$ tends to zero. Any scalar function of the phase coordinates continuous at the initial configuration in the product topology has **worst-case absolute error at least 1/2** along this orbit. The constant predictor 1/2 attains that bound. A continuous sensor using any fixed finite collection of current phases is covered.

This identifies the singular feature of this model. The global product is continuous in motion along each bounded interval, but discontinuous as a function of the phase configuration at the initial state. Pairs outside any fixed finite selection can change the answer by almost the entire scale. A detector with memory, or one measuring a stronger notion of closeness, requires a separate argument.

[BeatSensor](../lean/BeatSensor.lean) proves a general obstruction. **For any sequence of constant frequencies, a continuous nonnegative phase sensor that starts strictly positive must accumulate unbounded total reading.** Continuity gives a finite-coordinate neighbourhood where it stays above half its initial value. At sufficiently late returns the finitely many phases lie inside a smaller neighbourhood. Their fixed finite speeds give a common positive residence time on each visit. Choose disjoint visits and sum. This argument needs neither the band nor primes, assuming the sensor is continuous throughout and the motion consists of constant phase velocities.

## A controlled change to the measurement

Keep every oscillator, gap, starting phase and active count fixed. Give the first pair its original influence. For each later pair $i\ge1$, replace its factor by

$$
1-2^{-(i+1)}(1-r_i).
$$

This tapered sensor still uses infinitely many pairs. Dropping everything from pair $N\ge1$ onward changes its rate by at most $2^{-N}$, uniformly in the phases. To see this, telescope the product one factor at a time. Each drop is bounded by the weight of that factor. The uniform limit of continuous finite products is continuous. The whole tail after the first pair can suppress at most half of its reading, so the tapered clock lies between half and all of the one-pair clock. These estimates are a written argument and a Rust check. The general continuous-sensor obstruction is formalised in Lean.

At motion 24 the tapered clock registers **12.1227** while the original registers **0.4112**. Both have 746 active oscillators at that instant. The difference comes entirely from how they contribute. A count of participants alone cannot diagnose a finite clock budget.

The [fluid follow-up](clock-slice.md) tests how spatially different readings would affect incompressibility.

## Numerical check and scope

[Rust](../examples/beat_clock.rs) prepares 768 distinct prime pairs once. They suffice through motion 24. The [samples](../results/beat_clock.csv) use midpoint integration with step 1/256. At 24 the one-pair clock reads 14.8367, four pairs read 3.5137, and both 32 pairs and the infinite clock round to 0.411159. The 32-pair trace would obscure the infinite trace at chart resolution. The log rate is about −824. Floating-point exponentiation can underflow here. The integral bound comes from Lean independently of the numerical plateau.

The construction retains an upstream parameter and assumes a global product, specially spaced frequencies and initially aligned pairs. It shows how a finite record can accompany reversible motion. It gives no derivation of those conditions from fluid dynamics, no identification of the reading with physical time and no contradiction of a Navier–Stokes blow-up proof. A useful fluid test would specify an observable and measure whether modes beyond every fixed cutoff can still change its rate by order one at late returns.

Run `scripts/reproduce.sh` for the numerical experiments and `scripts/check-lean.sh` for Lean. With the replay dependencies installed, `python3 scripts/replay-windows.py --beat` checks the [export and negative control](../results/beat_clock_audit.txt).
