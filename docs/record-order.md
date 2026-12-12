# Which records contain other records?

Comparing three phases gives a simple test. If we retain the signed differences AB and BC, adding them recovers AC. If we keep only the earlier [pair overlap](relations.md), AC can remain undecidable. The same phase system supports different orders of information depending on what the observer keeps.

![The two recoverability orders on three labels](../results/record_order.svg)

[Signed comparison proofs](../lean/RecordOrder.lean) · [Overlap proofs](../lean/PairKnowledge.lean) · [Rust](../examples/record_order.rs) · [Exhaustive checks](../results/record_order.csv) · [Independent replay](../results/record_order_audit.txt)

## What is ordered?

Take labels with no positions or ordering. A configuration assigns each label a phase. A record specification says which labelled comparisons are retained. For two specifications A and B, write $A\preceq B$ if every two configurations agreeing on the readings in B also agree on every reading in A.

This compares the questions the records can answer across all allowed inputs. It differs from asking whether a particular reading happens to settle another question. Two specifications are equivalent if each determines the other. The equivalence classes are partially ordered. Some pairs are incomparable, and a larger record can contain both. Several routes can therefore converge to the same information.

No times, paths through space or transitions between configurations occur in this definition. The input includes a set of jointly meaningful comparisons on one configuration. Retaining the identities and outcomes of individual comparisons is essential. A single product of all scores would discard those identities.

## Signed differences

Let phases take values in any nontrivial additive commutative group, for example angles modulo a full turn. Record $x_i-x_j$ with the ordered labels attached. This supplies an orientation convention for differences. Adding the same offset throughout a connected component leaves every reading unchanged.

[RecordOrder.recover_iff](../lean/RecordOrder.lean) proves the converse criterion. B determines A exactly when every pair queried by A belongs to the same connected component of B. Differences telescope along any path. For disconnected endpoints, shift one whole component by a nonzero group element. All readings in B stay fixed while the requested difference changes. The edges describe retained comparisons, without an assumption of physical adjacency.

A new signed reading strictly expands the distinctions available precisely when it connects two previously separate components. With $n$ labels one can make at most $n-1$ such additions without forgetting or changing the configuration. Counting all comparisons as separate commits would overcount. Each strict addition decreases the number of components by one, so this bound is attained by a spanning tree.

## Overlap alone

Take the same labels with circular phases. Keep each value $1+\min(0,\cos(a-b))/2$ separately. Pick any missing pair. Set the two selected phases to $\pi/2$ and every other phase to zero. Now change just one selected phase to $-\pi/2$. Comparisons to all the other phases remain unchanged. The selected pair goes from 1 to 1/2.

Thus even all other readings together cannot guarantee recovery of that pair. The general [PairKnowledge.isolate](../lean/PairKnowledge.lean) argument uses two settings indistinguishable against a third setting. It applies to other detectors satisfying those hypotheses. For distinct unordered pairs, recoverability here is exactly subset inclusion.

The quantifier matters. Each missing comparison has a witness configuration of its own. The result does not make all pair readings statistically independent, nor does it guarantee that every missing comparison is ambiguous at every configuration.

## How many coordinates are needed?

Require a stamp of $d$ real coordinates per specification such that $A\preceq B$ **if and only if** every coordinate of A is at most the corresponding coordinate of B. For an unrestricted collection of $k$ independently selectable comparisons ordered by subset inclusion, the exact answer is $k$.

* A singleton must exceed its complement in at least one coordinate. Two different singletons cannot use the same witness coordinate, since each lies inside the other's complement.
* The $k$ membership bits attain the bound.

For the overlap detector on all pairs of $n$ labels this gives $n(n-1)/2$ coordinates. For signed differences the same argument on a star gives a lower bound of $n-1$ for the full order, and an exact bound for that star. [RecordOrder.unbounded](../lean/RecordOrder.lean) rules out any fixed finite coordinate count for all **finite** signed records on an infinite label set. Each counterexample uses only a finite star.

This is an order dimension constraint. An arbitrary decoder, an ordering that breaks ties between incomparable records, or a restriction to one nested history would change the question. In particular, the result cannot establish the number of physical dimensions from a single scalar time series.

## Can a reversible operation leave a record?

Consider retaining the phase configuration and translating a register from $m$ to $m+x_i-x_j$. Swapping the inputs undoes the write. Translations commute, so their final sum need not encode the order in which they were performed.

[RecordOrder.prepared](../lean/RecordOrder.lean) checks a cost of exact decoding. With distinct labels, unrestricted phases and independent choice of the register from a nonempty allowed set, the final register alone determines the written difference exactly when the starting offset has a single allowed value. Two possible offsets can be exchanged with two possible phase differences to give identical final values. A known offset need not be zero. Extra side information or correlations change this conclusion.

The operation models a reversible relation with designated input and output roles. Those roles and the preparation of a readable register are extra structure. Recoverability alone does not orient physical history. An observer who keeps growing records could use their inclusion order as a candidate for before and after. Reversing, overwriting or erasing a register remains possible in the algebra.

## Check on identical inputs

Rust exhaustively evaluates the two detectors on phases chosen from four quarter turns. A common angular shift removes one redundant label value. For five labels this leaves 256 configurations. For every pair of configurations the program records which readings distinguish them, then finds all questions recoverable from each subset. A separate binary-phase check compares the kernel of the observation map with graph connectivity on every ordered pair of subsets.

| Labels | Possible comparison sets | Signed classes | Overlap classes | Redundant signed additions | Redundant overlap additions |
|---:|---:|---:|---:|---:|---:|
| 3 | 8 | 5 | 8 | 3 / 12 | 0 / 12 |
| 4 | 64 | 15 | 64 | 96 / 192 | 0 / 192 |
| 5 | 1,024 | 52 | 1,024 | 3,620 / 5,120 | 0 / 5,120 |

An addition is a choice of a comparison set and one missing pair. The counts weight those choices equally. The larger number of overlap classes reflects fewer guaranteed deductions from other readings. The signed readings themselves determine the overlaps.

The connectivity argument has a standard precedent in [Singer's work on angular synchronization](https://pmc.ncbi.nlm.nih.gov/articles/PMC3003935/). The dimension argument uses the [standard example in order theory](https://trotter.math.gatech.edu/papers/150-Comparing_Dushnik_Miller.pdf) familiar from [vector-clock lower bounds](https://users.ece.utexas.edu/~garg/dist/chakarat-thesis.pdf). No priority claim is made. The point here is to compare the two detectors and the assumptions needed to call a reversible write a record.

Run `scripts/reproduce.sh` for the numerical checks and diagram. Run `python3 scripts/replay-windows.py --records` with the Lean replay dependencies installed for the two new modules and their prerequisites.
