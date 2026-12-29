# The second deletion inequality on seven weighted rows

This result is part of [*An inequality for deleting one row*](../../paper/deleted-rows.pdf): Theorem 1.3 (a) for seven rows.

Lean proof of Theorem 1.1 of [*Deleting one of seven rows*](../../paper/seven-deletions.pdf). Take seven rows of labels with the [weights and conflicts of *Two inequalities*](../Definitions.lean): each row has total mass 2, and the labels in conflict with one label have total mass at most 1. Let *Z<sub>r</sub>* be the weight of the conflict-free choices of one label from every row except *r*.

**Theorem** (`seven_rows_reciprocal` in [Second.lean](Second.lean)). Every *Z<sub>r</sub>* is positive, and the sum of 1/*Z<sub>r</sub>* over the seven rows is at most 1.

The proof has two parts.

1. Five linear inequalities, for all numberings of the rows: *Z*₁ ≥ 2, 4*Z*₁ + *Z*₂ ≥ 20, *Z*₁ + *Z*₂ + *Z*₃ ≥ 18, *Z*₂ + … + *Z*₇ ≥ 42 and 4*Z*₁ + *Z*₂ + … + *Z*₆ ≥ 60. Each has a certificate in [`computations/deletions/certificates`](../../computations/deletions/certificates). [generate.py](generate.py) writes it as Lean data, and the kernel expands it, without `native_decide`. [Sample](Sample.lean) has the probabilities of patterns, [Checker](Checker.lean) and [Soundness](Soundness.lean) the check and its correctness, [Bound](Bound.lean) and [Bridge](Bridge.lean) the step to the numbers *Z<sub>r</sub>*.
2. [Reciprocal](Reciprocal.lean) derives the theorem from these five inequalities for seven numbers in increasing order, and [Sorting](Sorting.lean) numbers the rows in this order.

The equality case (Theorem 1.2 of the paper) and the results for six rows in the paper are not in this project. For six rows there is [another Lean proof](../SixRows/Six.md), with equality.

## Reproduction

With Lean and Mathlib 4.37.1, run in the parent directory

```sh
lake exe cache get
bash SevenRows/check.sh
```

The script writes about 750 files (55 MB) to `SevenRows/Data` and builds them. This takes several hours of processor time. A single file needs up to 3 GB of memory. The files are not in the repository.

AI systems developed the argument, the formalization and the text under Sinity's direction. No independent human review is claimed.
