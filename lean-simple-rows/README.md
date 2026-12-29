# Simple rows, nested rows and rows with free labels, in Lean

The paper named below is now divided between two papers. The theorems proved here are Theorems 8.4, 7.1, 7.3 and 9.2 of [*Counting independent transversals at twice the maximum degree*](../paper/independent-transversals.pdf). The numbers below are those of the [earlier paper](../paper/special-classes.pdf), and [this table](../paper/NUMBERS.md) has the new ones.

Lean 4 proofs of Theorems 3.3, 4.1, 4.3 and 4.4 of *When are there at least 2d^n independent transversals?* ([PDF](../paper/special-classes.pdf)). This Lake project uses the library `NestedHalves` of the [main project](../), and Lean and Mathlib 4.37.1.

A graph has *n* rows of 2*d* labels, and every label has at most *d* neighbours in other rows, its conflicts. *N* is the number of independent transversals.

| In the paper | Lean name | Statement |
|---|---|---|
| Theorem 3.3 | `free_labels` | If at least *d*/2 labels of every row have no conflicts, then *N* ≥ (6*d*/5)<sup>*n*</sup>. |
| Theorem 3.3 | `free_labels_two_mul` | Under the same condition *N* ≥ 2*d*<sup>*n*</sup>. |
| Theorem 4.1, for graphs | `simple_rows` | All rows but at most seven are of one of three kinds: two halves of *d* labels with nested neighbourhoods; conflicts with at most one other row; conflicts with at most two other rows, at most *d*² with each. Then *N* ≥ 2*d*<sup>*n*</sup>. |
| Theorem 4.3 | `nested` | If in every row, of any two labels one has all conflicts of the other, then *N* ≥ (√2 *d*)<sup>*n*</sup>. |
| Theorem 4.4 | `single_label` | If all rows but at most two consist of two halves with nested neighbourhoods, then every label of these two rows is in at least *d*<sup>*n*−1</sup> independent transversals. |
| Theorems 3.3 and 4.3, with masses | `free_labels_masses`, `nested_masses` | The same for labels with masses and conflicts with strengths in [0, 1]. |

All names are in the namespace `CheckUnusedClasses`. [`CheckUnusedClasses.lean`](CheckUnusedClasses.lean) has the statements with Mathlib definitions only. In `UnusedClasses`, `FreeLabels` proves Theorem 3.3, `Nested` Theorem 4.3, `Average` and `SimpleRows` Theorem 4.1, and `Rooted` Theorem 4.4. `Weighted` chooses the label of one row last; `Graph` and `Count` go from probabilities to graphs and masses. The proof of Theorem 3.3 adds the rows in some order and in the reverse order. For at most seven rows the certificates in [`lean-few-rows`](../lean-few-rows/) are used.

    lake exe cache get
    lake build
    lake comparator --config comparator.json

The build ends with the axiom report. All theorems use only `propext`, `Classical.choice` and `Quot.sound`. There is no `native_decide`, and no `sorry` outside [`UnusedClassesChallenge.lean`](UnusedClassesChallenge.lean), which has the statements without proofs. Comparator compared the two files and accepted the proofs with Lean's own kernel and with the independent checker NanoDa, on our own machine. The proofs were written by AI agents, and no person has reviewed them.
