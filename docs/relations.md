# What do we assume before there is a clock?

The hypothesis is that relations among oscillators could give rise to records from which observers reconstruct order, duration and spatial geometry. The project has separate models of parts of that proposal. No theorem here derives spacetime.

## Where the extra structure enters

| Construction | Structure supplied to the model | What can be inferred within it |
|---|---|---|
| [Phase relations](../lean/RelationOnly.lean) | An unordered set of pair labels, pair membership, circular phase geometry and a product rule | A comparison independent of labelling and the angular origin of each pair |
| [Beat clock](beat-clock.md) | A common real parameter, linear phase evolution, initial alignment, indexed detunings and an angular reference | How a chosen reading accumulates along that evolution |
| [Prime returns](prime-time.md) | Integer ticks and modular phase signals | Correlations and dimension bounds for their linear representations |
| [Network clocks](local-clock.md) | Graph edges and laboratory rates | How the graph affects reports |
| [Fluid clocks](clock-balance.md) | A spatial manifold, time coordinates, fields, derivatives and a map between readings | Consistency conditions for a proposed spacetime description |

A label says which relation is being discussed. It gives no position or distance. Pair membership specifies which phases are compared. It does not establish proximity, a communication speed or a physical interaction. Even representing many relations in one mathematical configuration assumes they can be considered jointly. Calling that configuration a simultaneous physical snapshot would require another assumption.

The beat model's real parameter can be interpreted as metatime. That interpretation still supplies a global ordering, an additive parameter and a measure of elapsed motion. The fact that a detector never reads the parameter does not remove it from the dynamics. The similarity variable in the fluid model is constructed from an existing time coordinate. Identifying either parameter with an upstream physical quantity is a separate hypothesis.

## A hidden angular reference

The previous detector uses the phase difference to decide participation. Its full response also uses each phase separately. In [reference_matters](../lean/RelationOnly.lean), Lean checks two readings at the same separation.

| Angles | Separation | Beat response | Relational score for one pair |
|---|---|---:|---:|
| $0,\pi$ | $\pi$ | 0 | 1/2 |
| $\pi/2,3\pi/2$ | $\pi$ | 1/4 | 1/2 |

A physical reference could justify the difference. In that case the reference must be included among the relations or supplied by the observer.

## A comparison without a timeline

For any type of labels $I$, consider two angular representatives $a_i,b_i$ per label. Only the scalar overlap $c_i=\cos(b_i-a_i)$ enters the comparison. Define

$$
w_i=1+\tfrac12\min(0,c_i),\qquad
S=\inf_{F\subseteq I,\ F\text{ finite}}\prod_{i\in F}w_i.
$$

The infimum ranges over all finite subsets. No distinguished first pair, traversal, order of arrival or sequence of measurements is required. Each pair may choose its own angular origin. Swapping its entries or reflecting both angles also leaves the factor unchanged. Relabelling by any bijection preserves the score.

Every finite collection of $N$ pairs has score at least $2^{-N}$. If arbitrarily large finite subsets have every overlap at most $-1/2$, their products are at most $(3/4)^N$ and the whole score is zero. The distinction is static. Zero carries no claim that a clock stopped or that a physical process took infinite time.

This score is one chosen aggregation rule. Pairing, the circular state space, the factor formula and the product are inputs. Independence, prime frequencies and physically simultaneous participation have not been established. The previous beat clock's integrated bounds do not transfer to this score.

## What would make a record earlier?

Suppose every allowed transition can be traversed in both directions. A scalar required to be nondecreasing on **every** such transition must take equal values at both ends. Lean proves this elementary implication in `reversible_flat`. Reversibility of equations alone does not imply that an observer's actual record includes both orientations.

The [record-order construction](record-order.md) distinguishes records by what other records are recoverable from them. If one record contains another, that gives a candidate information order. Inclusion alone supplies neither a physical arrow nor a duration. Branching, spatial distance and a common time coordinate would each require further justification.

[Lean source](../lean/RelationOnly.lean) · [Axiom checks](../results/axioms/RelationOnly.txt) · [Independent replay](../results/relations_audit.txt)

Run `python3 scripts/replay-windows.py --relations` with the replay dependencies installed. The earlier modules are included to compare against the original detector.
