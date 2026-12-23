# Clear sets of rows, in Lean

Lean 4 proofs for the paper *Clear sets of rows: a counting inequality for independent transversals* ([PDF](../paper/sets-of-rows.pdf)). This is a Lake project of its own, separate from the project in the main folder. It uses Lean and Mathlib 4.37.1.

There are *n* rows of labels, and a probability distribution on the labels of every row. Labels of different rows may be in conflict. One label is chosen from each row, independently. The total weight of the conflicts of a label in the other rows is at most 1/2. A row is *clear* if its chosen label is in conflict with no other chosen label.

## Statements

[`ClearSetsOfRows.lean`](ClearSetsOfRows.lean) contains the statements, written with Mathlib definitions only, and prints the axioms they use.

| In the paper | Lean name | Statement |
|---|---|---|
| Theorem 1.1 | `ClearSetsOfRows.choose_le` | For *n* ≥ 6000*m* the mean number of sets of *m* clear rows is at least C(*n*, *m*)/2<sup>*m*</sup>. |
| | `ClearSetsOfRows.choose_eq_iff` | For *m* ≥ 2 and *n* ≥ 6000*m* equality holds exactly for the unions of rings with more than *m* rows each. The rings are the cycles of a permutation *σ* of the rows, and one half of each row *i* is in conflict with one half of row *σ*(*i*). |
| Theorem 1.2 | `ClearSetsOfRows.pairs_and_rings` | Let the mean number of clear rows be *n*/2 + *X*. After labels have been split into two parts, conflicts of total weight at most 192*X* can be removed so that the rest has this form: some rows are matched in pairs and have conflicts only inside their pair; every other row consists of two halves of weight 1/2, and each half has conflicts with at most one half of another row, with at most one such match between two rows. |
| Theorem 8.2 | `ClearSetsOfRows.choose_four_le` | For *n* ≥ 28 the mean number of sets of four clear rows is at least C(*n*, 4)/16. The cases 6 ≤ *n* ≤ 27 (Theorem 8.3 of the paper) are not in Lean; two programs check their certificates, see [`computations/sets-of-rows`](../computations/sets-of-rows/). |

In the two theorems for *n* ≥ 6000*m* each row has its own set of labels, and only labels of positive weight have to satisfy the condition on the weight of the conflicts. In the other two theorems all rows take their labels from one common set, and the condition also holds for labels of weight 0. This is no restriction, because the conflicts of such labels can be removed first.

The bounds for sets of three clear rows for *n* ≥ 4 are in [`lean-free-rows`](../lean-free-rows/).

## How it works

`ClearSets/Basic.lean` has the definitions. In `ClearSets/PairsRings`, `Matrix.lean` compares the weights of the conflicts between any two rows: if *X* is small, almost all of them lie on pairs of rows and on edges between rows with exactly two edges. `Rows.lean` cuts each of these rows into two halves, one for each edge.

`ClearSets/ManyClear` has the proof of Theorem 1.1. For the bound it removes the conflicts that Theorem 1.2 allows, one at a time. `Law.lean`, `Growth.lean`, `Hits.lean`, `Row.lean` and `Remove.lean` bound how much one removed conflict changes the mean number of sets of *m* clear rows. For the pairs and rings that remain, `Model.lean`, `Product.lean` and `Pairs.lean` compare this number with a coefficient of the product of 1 + *c*<sub>*i*</sub>*z*, where *c*<sub>*i*</sub> is the probability that row *i* is clear. `End.lean` puts the two estimates together. If equality holds, these estimates give *X* = 0. From there `Target.lean` works without Theorem 1.2: it shows that every label has all its conflicts in one row, that pairs of rows give more clear sets, and that the other systems are unions of rings; `Orient.lean` gives the rings a direction, and `Agree.lean` counts the clear rows in them. This part uses the matching polynomials of [`lean-free-rows`](../lean-free-rows/), which Lake builds as a package.

`ClearSets/FourRows` has the proof for four rows. `Bound.lean` replaces the number of sets of four clear rows by a smaller polynomial in the numbers of conflicts. The mean of this polynomial minus *n*(*n* − 1)(*n* − 2)(*n* − 3)/16 is a sum of 1067 nonnegative terms, whose coefficients are polynomials in *n* − 28 with nonnegative coefficients. The list was found by computer and is in `certificates/rows28.json`. `scripts/generate.py` writes it as the Lean files in `ClearSets/FourRows/Data`, in 32 blocks. `Checker.lean` is a small program that compares both sides, `Soundness.lean` proves that it is right, and Lean's kernel runs it. The list and the script need not be trusted.

## Checking it

    lake exe cache get
    LEAN_NUM_THREADS=2 lake build
    lake comparator --config comparator.json

`ClearSets/FourRows/Data/Sum.lean` needs 4.4 GB of memory and the 32 blocks up to 3.5 GB each. `LEAN_NUM_THREADS=2` lets Lean check two files at a time, so 8 GB of free memory are enough. With less, use `LEAN_NUM_THREADS=1`; with much more, leave it out.

The build ends with the axiom report. All theorems use only `propext`, `Classical.choice` and `Quot.sound`. [`ClearSetsChallenge.lean`](ClearSetsChallenge.lean) has the same definitions and the statements with `sorry`, as the input for Comparator.

The proofs are checked by Lean's own kernel. The independent checkers NanoDa and con-ron accepted all four theorems listed in [`comparator.json`](comparator.json), with everything they depend on, and so did Comparator with Lean's own kernel. The proofs were written by AI agents, and no person has reviewed them.
