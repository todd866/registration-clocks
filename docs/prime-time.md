# One tick, many prime clocks

A single counter can generate an infinite family of orthogonal signals. It can also generate a strictly increasing clock whose rate becomes increasingly predictable. What could an observer recover if the counter itself were hidden?

[Lean proofs](../lean/PrimeTime.lean) · [Rust enumeration](../examples/prime_time.rs) · [Results](../results/prime_time.txt) · [Axiom audit](../results/axioms/PrimeTime.txt)

## What comes back at 12?

A clock of period $p^j$ reads $n$ modulo $p^j$. A return means the reading is zero. Each returning level contributes one factor of $p$.

| Tick | Returning prime powers | First level only | All levels |
|---|---|---|---|
| 12 | 2, 4, 3 | 2 × 3 = 6 | 2 × 2 × 3 = 12 |
| 18 | 2, 3, 9 | 2 × 3 = 6 | 2 × 3 × 3 = 18 |
| 72 | 2, 4, 8, 3, 9 | 2 × 3 = 6 | 2 × 2 × 2 × 3 × 3 = 72 |

At any positive tick only finitely many levels return. The depth on axis $p$ is the exponent $v_p(n)$. Summing the log weights gives

$$
\sum_{d\mid n}\Lambda(d) = \sum_p v_p(n)\log p=\log n .
$$

Here $\Lambda(p^j)=\log p$ for $j\ge1$ and vanishes elsewhere. Lean's `integer_return` exponentiates Mathlib's von Mangoldt identity. The empty product accounts for tick 1.

There is a second way to read the same exponents. Give prime $p$ the continuous phase $z_p(s)=e^{-is\log p}$. The integer labels the joint harmonic

$$
\prod_{p\mid n} z_p(s)^{v_p(n)}=e^{-is\log n}.
$$

For 12 this is two copies of the 2 phase and one copy of the 3 phase. The harmonic identity holds for every real $s$. Exact simultaneous resets of two distinct log-prime phases at nonzero $s$ would force a rational ratio of their logarithms, contradicting unique factorisation. The discrete returns and continuous frequencies play different roles. See [PrimePhaseCycles](https://github.com/todd866/nine-fourths/blob/main/lean/mathlib/Unification/PrimePhaseCycles.lean), [PrimeTicks](https://github.com/todd866/nine-fourths/blob/main/lean/mathlib/Unification/PrimeTicks.lean) and [PrimePeriodClocks](https://github.com/todd866/nine-fourths/blob/main/lean/mathlib/Unification/PrimePeriodClocks.lean).

## Where the branching occurs

Refine a reading $r$ modulo $B$ to modulus $Bp$. The $p$ distinct possibilities are $r+Bj$ for $0\le j<p$ (`branch`, `distinct_children`). For example, 0 modulo 4 splits into 0 and 4 modulo 8. Successively reading more digits on each prime axis gives the usual profinite picture. Branches describe what remains possible given a record. Multiplication itself permits paths to rejoin, as both 2 × 3 and 3 × 2 reach 6.

**The singularity is in recovering order.** If a finite set of readings agrees at tick $n$, it agrees again at $n+kL$ for every positive $k$, where $L$ is a common multiple of their periods. Consequently every finite neighbourhood of a positive tick contains ticks with arbitrarily large log value (`later_copy`, `log_record_unstable`).

Suppose a nondecreasing real reading rises between two positive ticks. Ask for precision finer than that rise at the earlier tick. Whatever finite readings suffice, a later copy beyond the second tick violates the precision request. Thus **every nondecreasing real reading continuous in the residue topology is constant on positive ticks** (`order_obstruction`). Knowing a bound on elapsed time or remembering wrap counts changes the problem. This theorem concerns snapshots on an unbounded horizon. It gives no physical divergence.

## When concentration forces dimension

Take centred unit-variance signals with correlations $\rho_{ij}$, nonnegative weights summing to one, and weighted mean variance $V$. Suppose all correlations are at least $-\delta$, with $0\le\delta\le1$. In any common real linear representation of dimension $d$, `inverse` gives

$$
1\le d\sum_{ij}w_iw_j\rho_{ij}^2\le d\big[(1-\delta)V+\delta\big].
$$

The first inequality follows by applying Cauchy–Schwarz to the diagonal of the weighted second moment matrix, whose trace is one. The second uses $(1-\rho)(\rho+\delta)\ge0$. No independence assumption enters. If $V$ and $\delta$ both tend to zero along a sequence of measurements, `unbounded` rules out every fixed finite linear dimension. Equal and opposite signals illustrate why cancellation matters. A single uncertain positive speed also preserves every before-and-after relation on the real line (`ordered_scalar`).

For a concrete example sample $t=1,\ldots,M$ uniformly over a common period of $N$ distinct primes. Define

$$
X_p(t)=\frac{p\,\mathbf{1}_{p\mid t}-1}{\sqrt{p-1}},\quad
A_N(t)=\frac1N\sum_p X_p(t),\quad
T(n)=\sum_{t=1}^n (1+A_N(t)/2).
$$

Counting multiples gives mean zero and unit variance for each signal. Distinct primes return together exactly once per product period. Their centred overlap is zero. Lean proves $\mathbb E[A_N^2]=1/N$ (`mean_square`), strict increase of $T$ (`forward`) and $A_N(M)\ge1$ (`aligned`). The variance of the **rate** is $1/(4N)$. Chebyshev bounds the fraction with $|A_N|\ge r$ by $1/(Nr^2)$ for $r>0$. Rare synchronous peaks persist.

The Rust run enumerates 9,699,690 ticks for eight primes. The mean square is 0.125 and the peak is about 2.717. Repeating period 2 eight times gives mean square 1. These are full-cycle results. A short recording may miss the peak entirely.

The infinite statement uses pairwise periods, avoiding any uniform distribution on all integers. Any real inner-product space reproducing all those overlaps must be infinite-dimensional (`prime_dimension`). A single counter generated every signal. This is a lower bound on the dimension needed to preserve correlations. Inferring physical degrees of freedom would require further constraints on how the system generates the observations. Applying the bound to a biological clock would require separately observed or experimentally isolated channels and error bounds on their correlations. The renewal trace alone supplies neither.

## Why addition is the next test

The first level across all primes gives the radical. For $1+8=9$, the product $abc=72$ has radical 6. The deeper levels supply the missing multiplicities. The [Waterloo catalogue of Alpöge's statements](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/) describes the abc question in terms of the radical and height. For coprime positive $a+b=c$, can $c$ be bounded by a constant depending only on $\varepsilon>0$ times $\operatorname{rad}(abc)^{1+\varepsilon}$?

The return identity alone cannot supply this bound. Powers of 2 have arbitrarily large depth with first-level value fixed at 2. The extra information is the simultaneous additive constraint across the three records. A concrete next test is to track carries when refining $a+b=c$ modulo successive prime powers. The [reconstruction of the announcement](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf) is conjectural. Nothing here identifies the missing definition or proves abc.

## Reproduce

Run `cargo run --locked --offline --release --example prime_time` for the table. Run `scripts/check-lean.sh` with the pinned dependencies installed for the proofs. The counter in the Lean signal definitions is zero-indexed, so index zero denotes tick one.
