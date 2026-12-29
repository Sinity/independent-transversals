# Perfect conflict graphs, in Lean

The paper named below is now divided between two papers. The theorem proved here is Theorem 7.1 of [*A weighted counting conjecture for independent transversals*](../paper/weighted-counts.pdf). The numbers below are those of the [earlier paper](../paper/special-classes.pdf), and [this table](../paper/NUMBERS.md) has the new ones.

Lean 4 proof of Theorem 9.1 of *When are there at least 2d^n independent transversals?* ([PDF](../paper/special-classes.pdf)). This Lake project uses [`lean-simple-rows`](../lean-simple-rows/), only for the case of at most seven rows in `perfect_spread`, and Lean and Mathlib 4.37.1.

A graph has *n* rows of 2*d* labels, and every label has at most *d* neighbours in other rows, its conflicts. *K* is the graph with every row made a clique. The theorems assume that *K* is perfect: in every induced subgraph the chromatic number is the size of the largest clique. *N* is the number of independent transversals, *E* the number of conflicts, and *S* the sum of *k*(*d* − *k*)/*d*³ over all labels and all other rows, where *k* is the number of neighbours of the label in that row.

| Lean name | Statement |
|---|---|
| `perfect_graph` | *N* ≥ (2*d*)<sup>*n*</sup> 2<sup>−*E*/*d*² + *S*/6</sup>. |
| `perfect` | *N* ≥ *d*<sup>*n*</sup>. |
| `perfect_few_conflicts` | *N* ≥ 2*d*<sup>*n*</sup> if *E* ≤ (*n* − 1)*d*². |
| `perfect_spread` | *N* ≥ 2*d*<sup>*n*</sup> if no label has more than *d*/2 neighbours in any one other row. |
| `perfect_masses` | The first bound for labels with masses. |

All names are in the namespace `CheckPerfectRows`. [`CheckPerfectRows.lean`](CheckPerfectRows.lean) has the statements with Mathlib definitions only. In `PerfectRows`:

- `Polytope` proves Chvátal's theorem that the independent sets of a perfect graph span all nonnegative weights with sum at most 1 on every clique, first for integer weights and then by a limit.
- `Entropy` has the distribution of largest entropy with given marginals. It is not differentiated; near the maximum it is bounded above by a smooth function.
- `Second` has the second derivatives at a local maximum, and `Bethe` Proposition 9.3, here for all independent sets.
- `Tuples` and `Series` have (9.1) and (9.2), and `Main` has the end of the proof.

Not in Lean: Lemma 9.2, which says that certain graphs are perfect, the gluing of perfect graphs, and the example.

    lake exe cache get
    lake build
    lake comparator --config comparator.json

The build ends with the axiom report. All theorems use only `propext`, `Classical.choice` and `Quot.sound`. There is no `native_decide`, and no `sorry` outside [`PerfectRowsChallenge.lean`](PerfectRowsChallenge.lean), which has the statements without proofs. Comparator compared the two files and accepted the proofs with Lean's own kernel and with the independent checker NanoDa, on our own machine. The proofs were written by AI agents, and no person has reviewed them.
