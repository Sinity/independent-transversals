# Where the factor 2 comes from, in Lean

The paper named below is now divided between two papers. The question (10.1) and Theorem 10.1 are (9.1) and Theorem 9.3 of [*Counting independent transversals at twice the maximum degree*](../paper/independent-transversals.pdf). Theorem 10.4 belongs to Theorem 1.1 of [*A weighted counting conjecture for independent transversals*](../paper/weighted-counts.pdf). The numbers below are those of the [earlier paper](../paper/special-classes.pdf), and [this table](../paper/NUMBERS.md) has the new ones.

Lean 4 proofs for Section 10 of *When are there at least 2d^n independent transversals?* ([PDF](../paper/special-classes.pdf)). This is a Lake project of its own. It uses Lean and Mathlib 4.37.1.

A graph has *n* rows of 2*d* labels. For a label *a* of a row let *N*(*a*) be the number of independent transversals that contain *a*.

| In the paper | Lean name | Statement |
|---|---|---|
| (10.1) for *n* ≤ 3 | `geometric_mean` | If every label has at most *d* neighbours in other rows, then in every row the geometric mean of the numbers *N*(*a*) is at least *d*<sup>*n*−1</sup>. |
| Theorem 10.1, groups of at most two rows | `hub` | The rows other than *r* fall into groups of at most two rows, without edges between different groups. Every label of these rows has at most *d* neighbours in other rows, and every label of *r* has at most *d* in each group. Then the geometric mean of *N*(*a*) over row *r* is at least *d*<sup>*n*−1</sup>, and there are at least 2*d*<sup>*n*</sup> independent transversals. |
| Theorem 10.4, forests | `forest` | If the graph of linked rows is a forest, and every label has at most *d* neighbours in each other row, there are at least 2*d*<sup>*n*</sup> independent transversals. |
| The same with masses | `geometric_mean_masses`, `hub_masses`, `forest_masses` | Labels with masses and conflicts with strengths in [0, 1]; for forests also with positive weights on the labels. |

All names are in the namespace `CheckFactorTwo`. [`CheckFactorTwo.lean`](CheckFactorTwo.lean) has the statements with Mathlib definitions only. In `FactorTwo`, `Link` is about one link, `Pair` about a row and two others, and `Choices` about independent choices; `Hub` and `Forest` prove the two theorems, and `Count` goes to masses and graphs.

    lake exe cache get
    lake build
    lake comparator --config comparator.json

The build ends with the axiom report. All theorems use only `propext`, `Classical.choice` and `Quot.sound`. There is no `native_decide`, and no `sorry` outside [`FactorTwoChallenge.lean`](FactorTwoChallenge.lean), which has the statements without proofs. Comparator compared the two files and accepted the proofs with Lean's own kernel and with the independent checker NanoDa, on our own machine. The proofs were written by AI agents, and no person has reviewed them.
