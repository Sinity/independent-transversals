# When does an independent transversal survive?

This project verifies parts of the [paper](../paper/percolation.pdf) in Lean 4.37.1. The manifest pins Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. With Lean and Lake available through elan, run in this directory

```bash
lake exe cache get
lake env bash check.sh
```

The check compiles fresh copies of the two files in a temporary directory. It compares all 16 requested axiom reports with the list of declarations in the source files and permits only `propext`, `Classical.choice` and `Quot.sound`. It also needs Python 3 for the report check. The [finite examples](../computations/percolation/) run separately.

## Theorem A

[ForestSampling.lean](ForestSampling.lean) proves `ForestSampling.forest_bound`. For a system built by leaf additions with independent samples from finite probability spaces, let Q be the product of the one-half hit parameters and B the product of the two-half parameters. Success has probability at least 2Q − B. Requiring the choice in any one row to lie in a specified set of mass at least one leaves probability at least Q.

* A `Stage` has an outcome space, a nonnegative law of total weight one, a choice space and a relation `ok` giving the available choices. A `Row` has total label mass two and assumes both chord bounds of (1). Its parameters satisfy 0 ≤ b ≤ q. The upper bound q ≤ 1 follows from the hit bound for the whole row. No within-row independence is assumed.
* `grow` multiplies the laws and keeps exactly those available choices that satisfy the given compatibility relation. Its tests are the old tests, lifted to the product, and the restrictions of mass at least one on the new row. The empty system succeeds surely and accepts the unrestricted test.
* To apply this to a forest, order each tree parent first. An old choice is a tuple of labels. A new row is compatible if its label avoids the parent label. For any tuple this leaves mass at least one in the child (`Link.forward`). For each child label it is a test of mass at least one on the parent (`Link.backward`). For a new root use the always-true relation, which lifts the unrestricted test. This translation from a graph to successive stages is a written argument.
* The proof carries both conclusions in the induction. In particular it establishes the estimate for a restriction on a newly added row by averaging over all available extensions. For the empty system the products are one. For a single unrestricted row the estimate becomes 2q − b.

## Other results

[Blockers.lean](Blockers.lean) uses namespace `Percolation`.

| Paper | Formal statement | Scope |
|---|---|---|
| A | `poisson_chords` | Both chord inequalities for the exponential hit function on [0,2]. The sampling interpretation and the fixed-list formula are written. |
| B | `ring_supermultiplicative`, `balanced_split_subset_step`, `balanced_split_ring_closure`, `poisson_hit_add` | Algebra for unions and row splitting. The events, correlation inequality and reconfiguration argument are written. |
| C | `six_draws`, `seven_draws` | Exact comparisons of the rational formula (2) at six draws and 2–5 pairs, and seven draws and 2 pairs. The formula, monotonicity and remaining ranges are written. |
| D | `no_third_pred_card_le`, `no_third_pred_stability_le`, `no_third_pred_cap_le` | The three set-family bounds in Section 6. The third uses m = n − 1. Four `c2_` theorems check the numerical combination of the bounds. Topology, reduction to two families and attainment are written. |

The condition `NoThirdPred` concerns the maximal proper members **below** each set. Merely bounding the number of immediate supersets by two would be insufficient. The seven nonempty subsets of a three-element set witness this in `two_succ_counterexample`.

Sinity directed the work. AI systems developed the proofs, code and text. There has been no independent human review. Code is licensed under Apache 2.0 and text under CC BY 4.0.
