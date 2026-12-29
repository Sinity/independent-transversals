# A core of arbitrary rows, weights and conflict components, in Lean

The paper named below is now divided between two papers. Theorem 3.2 is Theorem 8.3 of [*Counting independent transversals at twice the maximum degree*](../paper/independent-transversals.pdf). The others are in [*A weighted counting conjecture for independent transversals*](../paper/weighted-counts.pdf): Theorem 10.5 is Theorem 6.3, Lemma 10.6 belongs to Lemma 6.2, and Theorem 10.4 to Theorem 1.1. The numbers below are those of the [earlier paper](../paper/special-classes.pdf), and [this table](../paper/NUMBERS.md) has the new ones.

Lean 4 proofs of Theorems 3.2 and 10.5, Lemma 10.6 and part of Theorem 10.4 of *When are there at least 2d^n independent transversals?* ([PDF](../paper/special-classes.pdf)). This Lake project uses [`lean-perfect-rows`](../lean-perfect-rows/) and [`lean-simple-rows`](../lean-simple-rows/), and Lean and Mathlib 4.37.1.

A graph has *n* rows of 2*d* labels. *N* is the number of independent transversals. For two rows *j* and *i*, every label of row *j* has at most *D<sub>ji</sub> d* neighbours in row *i*.

| In the paper | Lean name | Statement |
|---|---|---|
| Theorem 3.2 | `core` | A set *M* of rows, the core, has at least 2*d*<sup>\|*M*\|</sup> independent transversals of its own. For a row *i* outside *M* let *e* be the sum of *D<sub>ji</sub>* over *j* in *M*, and *f* the sum over the other rows. If always *e* + *f* < 2, and (2 − *e*)(2 − *e* − *f*) ≥ 1 for *f* ≤ 1 or (2 − *e*)²(2 − *e* − *f*)²(1 − *e*)(3 − *e* − *f*) ≥ 1 for *f* > 1, then *N* ≥ 2*d*<sup>*n*</sup>. |
| Theorem 3.2 | `core_seven` | If every label has at most *d* neighbours in other rows, any one to seven rows can be the core. |
| Theorem 10.4(b), one block | `perfect_weights` | The bound of Theorem 9.1 for perfect conflict graphs, with positive weights on the labels. |
| Lemma 10.6 | `capacity`, `matchings` | Lower bounds for the weight of all choices of different columns, one for each row of a matrix. `capacity` is the form with weights of Proposition 9.3 for matchings. The paper states the lemma with entropies; `matchings` is the same bound as an inequality for all weights. |
| Theorem 10.5 | `components_weights` | Any two neighbours of a label in different rows are adjacent, and the neighbours of every label have mass at most 1. Then the weight of all independent transversals is at least twice the product of the geometric means of the weights in the rows. |
| Theorem 10.5 | `components` | The count: *N* ≥ 2*d*<sup>*n*</sup> if every label has at most *d* neighbours in other rows. This is Theorem 8.5 in [version 13 of the counting paper](../paper/independent-transversals-v13.pdf). |

All names are in the namespace `CheckWeightedClasses`. [`CheckWeightedClasses.lean`](CheckWeightedClasses.lean) has the statements with Mathlib definitions only. In `WeightedClasses`:

- `Orders` and `Core` prove Theorem 3.2, and `Weights` the bound for perfect conflict graphs.
- `Rook` proves that the graph "same row or same column" is perfect, and `Capacity` applies the entropy inequality of `lean-perfect-rows` to it.
- `Matching`, `Columns`, `Terminal` and `Reduce` prove the bound for matchings.
- `Pair`, `Components`, `Heavy` and `Classes` prove Theorem 10.5.

Not in Lean: Proposition 10.3, which glues two systems along a row, and so Theorem 10.4(b) for several blocks; and Lemma 10.6 in the form with entropies.

    lake exe cache get
    lake build
    lake comparator --config comparator.json

The build ends with the axiom report. All theorems use only `propext`, `Classical.choice` and `Quot.sound`. There is no `native_decide`, and no `sorry` outside [`WeightedClassesChallenge.lean`](WeightedClassesChallenge.lean), which has the statements without proofs. Comparator compared the two files and accepted the proofs with Lean's own kernel and with the independent checker NanoDa, on our own machine. The proofs were written by AI agents, and no person has reviewed them.
