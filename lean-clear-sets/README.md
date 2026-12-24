# Clear sets of rows, in Lean

Lean 4 proofs for the paper *Clear rows: a counting conjecture for independent transversals* ([PDF](../paper/clear-rows.pdf)): Theorems 1.2, 1.3, 2.1 and 5.5, the equality in Theorem 5.4, Corollary 6.1, Proposition 7.3 and the inequality with Chebyshev polynomials in Section 4. Most of its other theorems are in [`lean-free-rows`](../lean-free-rows/). This is a Lake project of its own. It requires the project in the main folder, for the bound (*d*/20)<sup>*n*</sup>, and `lean-free-rows`. It uses Lean and Mathlib 4.37.1. The name is that of an earlier paper, which is now part of this one.

There are *n* rows of labels, and a probability distribution on the labels of every row. Labels of different rows may be in conflict. One label is chosen from each row, independently. The total weight of the conflicts of a label in the other rows is at most 1/2. A row is *clear* if its chosen label is in conflict with no other chosen label.

## Statements

[`ClearSetsOfRows.lean`](ClearSetsOfRows.lean) contains the statements, written with Mathlib definitions only, and prints the axioms they use.

| In the paper | Lean name | Statement |
|---|---|---|
| Theorem 1.2 | `ClearSetsOfRows.choose_le` | For *n* ≥ 3000*m* the mean number of sets of *m* clear rows is at least C(*n*, *m*)/2<sup>*m*</sup>. |
| | `ClearSetsOfRows.choose_eq_iff` | For *m* ≥ 2 and *n* ≥ 3000*m* equality holds exactly for the unions of rings with more than *m* rows each. The rings are the cycles of a permutation *σ* of the rows, and one half of each row *i* is in conflict with one half of row *σ*(*i*). |
| Theorem 1.3 | `ClearSetsOfRows.pairs_and_rings` | Let the mean number of clear rows be *n*/2 + *X*. After labels have been split into two parts, conflicts of total weight at most 160*X* can be removed so that the rest has this form: some rows are matched in pairs and have conflicts only inside their pair; every other row consists of two halves of weight 1/2, and each half has conflicts with at most one half of another row, with at most one such match between two rows. |
| Theorem 5.5 | `ClearSetsOfRows.choose_four_le` | For every *n* the mean number of sets of four clear rows is at least C(*n*, 4)/16. |
| Inequality (2.2) | `ClearSetsOfRows.succ_le` | If *M*<sub>*m*</sub> is the mean number of sets of *m* clear rows, (*M*<sub>1</sub> − *m*)*M*<sub>*m*</sub> ≤ (*m* + 1)*M*<sub>*m*+1</sub>. There is no condition on the conflicts. |
| Theorem 2.1 | `ClearSetsOfRows.half_choose_le` | For 2*m* ≤ *n* + 2 the mean number is at least *X*(*X* − 1)⋯(*X* − *m* + 1)/*m*! with *X* = *n*/2. |
| | `ClearSetsOfRows.choose_mul_le` | For 2*m* ≤ *n* it is at least 4<sup>−*m*²/*n*</sup> C(*n*, *m*)/2<sup>*m*</sup>. |
| | `ClearSetsOfRows.choose_mul_le_all` | For every *m* it is at least 640000<sup>−*m*²/*n*</sup> C(*n*, *m*)/2<sup>*m*</sup>. |
| | `ClearSetsOfRows.choose_mul_pow_le` | For every *m* it is at least C(*n*, *m*)/40<sup>*n*</sup>, a step in the proof. |

In `pairs_and_rings` and `choose_four_le` all rows take their labels from one common set, and the condition also holds for labels of weight 0. This is no restriction, because the conflicts of such labels can be removed first. In the other theorems each row has its own set of labels, and only labels of positive weight have to satisfy the condition on the weight of the conflicts.

[`CheckMoreClearRows.lean`](CheckMoreClearRows.lean) has five more statements, also written with Mathlib definitions only:

| In the paper | Lean name | Statement |
|---|---|---|
| Section 4 | `MoreClearRowsCheck.chebyshev_le` | The pairs of *n* ≥ 1 points have weights in [0, 1/2], of sum at most 1 at every point. For *x* ≥ 1 the weighted matching polynomial, with the squares of the weights, is at least *T*<sub>*n*</sub>(*x*)/2<sup>*n*−1</sup>, where *T*<sub>*n*</sub> is the Chebyshev polynomial. |
| | `MoreClearRowsCheck.chebyshev_eq` | Equality for the cycle of *n* ≥ 3 points with weights 1/2, for all *x*. |
| Corollary 6.1 | `MoreClearRowsCheck.mean_eq_iff` | The mean number of clear rows is *n*/2 exactly for the unions of rings and pairs of rows in which every label has conflicts of weight 1/2 in the other row of its pair. |
| Theorem 5.4, equality | `MoreClearRowsCheck.three_eq_iff` | For *n* ≥ 7 the mean number of sets of three clear rows is C(*n*, 3)/8 exactly for the unions of rings with at least four rows each. The proof by hand in the paper, without a certificate, gives equality for *n* ≥ 10. |
| Proposition 7.3 | `MoreClearRowsCheck.signs_nonneg` | Every label has conflicts in at most one other row. Under a condition on each pair of rows, the mean of every elementary symmetric function of the signs of the rows (1 if clear, −1 if not) is nonnegative. |

The bounds for sets of two and three clear rows are in [`lean-free-rows`](../lean-free-rows/).

## How it works

`ClearSets/Basic.lean` has the definitions. In `ClearSets/PairsRings`, `Matrix.lean` compares the weights of the conflicts between any two rows: if *X* is small, almost all of them lie on pairs of rows and on edges between rows with exactly two edges. `Rows.lean` cuts each of these rows into two halves, one for each edge.

`ClearSets/ManyClear` has the proof of Theorem 1.2. For the bound it removes the conflicts that Theorem 1.3 allows, one at a time. `Law.lean`, `Growth.lean`, `Hits.lean`, `Row.lean` and `Remove.lean` bound how much one removed conflict changes the mean number of sets of *m* clear rows. For the pairs and rings that remain, `Model.lean`, `Product.lean` and `Pairs.lean` compare this number with a coefficient of the product of 1 + *c*<sub>*i*</sub>*z*, where *c*<sub>*i*</sub> is the probability that row *i* is clear. `End.lean` puts the two estimates together. If equality holds, these estimates give *X* = 0. From there `Target.lean` works without Theorem 1.3: it shows that every label has all its conflicts in one row, that pairs of rows give more clear sets, and that the other systems are unions of rings; `Orient.lean` gives the rings a direction, and `Agree.lean` counts the clear rows in them. This part uses the matching polynomials of [`lean-free-rows`](../lean-free-rows/), which Lake builds as a package.

`ClearSets/AllSizes` has the proof of Theorem 2.1. `Step.lean` goes from *m* to *m* + 1 clear rows, `Loss.lean` compares the result with C(*n*, *m*)/2<sup>*m*</sup>, and `Weighted.lean` carries the bound (*d*/20)<sup>*n*</sup> of the main project over to labels with weights. `All.lean` joins the two bounds.

`ClearSets/FourRows` has the proof for four rows. Let *u* be the number of clear rows. A certificate has two parts. The first is a polynomial φ in the numbers of conflicts, with φ ≤ *u*(*u* − 1)(*u* − 2)(*u* − 3) for every choice of labels. The second writes the mean of φ minus *n*(*n* − 1)(*n* − 2)(*n* − 3)/16 as a sum of nonnegative terms. There is one certificate for each *n* from 4 to 9, one for 10 ≤ *n* ≤ 27 and one for *n* ≥ 28; in the last two the coefficients are polynomials in *n* − 10 and *n* − 28. They were found by computer and are in `certificates`. `scripts/generate.py` writes them as the Lean files in the folders `Rows4` to `Rows10` and `Rows28`, with the terms in blocks.

`Checker.lean` is a small program that compares both sides of the second part, and `Soundness.lean` proves that it is right. For the first part, `Slopes.lean` does the same for *n* ≤ 27: one number, a slope, is enough for each pair of the number of conflicts and the number of rows that have one. For *n* ≥ 28 `Bound.lean` has a proof. Lean's kernel runs the programs, and the certificates and the script need not be trusted.

In `MoreClearRows`, `Matching.lean`, `Evaluate.lean` and `Chebyshev.lean` have the inequality of Section 4, `Homogeneous.lean` and `Signs.lean` Proposition 7.3, and `MeanEquality.lean` Corollary 6.1. For the equality in Theorem 5.4, `Certificate.lean` has a certificate with 59 terms, written by [`scripts/generate_three_rows_equality.py`](scripts/generate_three_rows_equality.py). Two of its terms are not needed for the bound. If equality holds, both have mean 0, and `ThreeRows.lean` concludes that every label has conflicts of weight 1/2, all in one row. `ThreeEquality.lean` finds the rings.

## Checking it

    lake exe cache get
    LEAN_NUM_THREADS=2 lake build
    lake comparator --config comparator.json
    lake comparator --config comparator-more-clear-rows.json

The certificates for four rows are about 200 files and take most of the time. With `LEAN_NUM_THREADS=2`, Lean checks two files at a time, and the build used up to 8.5 GB of memory. With `LEAN_NUM_THREADS=1` it used up to 5 GB.

The build ends with the axiom report. All theorems use only `propext`, `Classical.choice` and `Quot.sound`. [`ClearSetsChallenge.lean`](ClearSetsChallenge.lean) has the same definitions and the statements with `sorry`, as the input for Comparator.

The proofs are checked by Lean's own kernel. The independent checkers NanoDa and con-ron, and Comparator with Lean's own kernel, accepted the four theorems of the earlier version, with weaker constants and *n* ≥ 28 for four rows. They have not been run on the present nine theorems, which are listed in [`comparator.json`](comparator.json). Comparator accepted the five statements in [`comparator-more-clear-rows.json`](comparator-more-clear-rows.json) against [`MoreClearRowsChallenge.lean`](MoreClearRowsChallenge.lean), with Lean's own kernel and with NanoDa. The proofs were written by AI agents, and no person has reviewed them.
