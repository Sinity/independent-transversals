# The second deletion inequality on five weighted rows

This result is part of [*An inequality for deleting one row*](../../paper/deleted-rows.pdf): Theorem 1.3 (a) for five rows.

Sinity · 27 December 2026 · Supplement to [Two inequalities for counting independent transversals](../../paper/two-inequalities.pdf), version 2

Take the [weighted system of the paper](../Definitions.lean) with five rows. Each row has total label mass two. For every label, the total mass of labels in other rows conflicting with it is at most one. Let $Z_i$ be the weighted count of conflict-free choices after removing row $i$. The weight of a choice is the product of its label masses.

**Result.** Each $Z_i$ is at least two, and the sum of their reciprocals is at most one. Equality in the reciprocal inequality occurs precisely when the deletion counts in some order are

$$ (5,5,5,5,5),\qquad (4,4,6,6,6),\qquad (2,8,8,8,8). $$

The result extends the second inequality in Theorem 2.1 to five rows. It concerns a stronger weighted question than the ordinary five-row count. The unrestricted conjecture remains open.

## How the proof works

[Four.lean](Four.lean) applies the four-vertex graph inequality credited to BeiningWu in [Section 6 of the earlier counting paper](../../paper/degree-two-or-seven-rows.pdf) to each deletion. [Budget.lean](Budget.lean) tracks how much a marked conflict can lose across the different deletions. The key is to retain the overlap between losses at its two ends.

Let $E$ be the sum of products of label masses over unordered conflicting pairs in distinct rows, and put $\delta=5-E$. For nonnegative weights $p_i$ summing to one with $p_i+p_j\le1/2$ whenever $i\ne j$, the comparison in [Average.lean](Average.lean) gives

$$ \sum_i p_i Z_i\ge 5+\delta^2/9. \tag{1} $$

[Five.lean](Five.lean) deduces the reciprocal bound, including the case where the normalized reciprocal weights violate the pair restriction. [Equality.lean](Equality.lean) treats equality for the reciprocal bound. [Examples.lean](Examples.lean) realizes the last vector above.

## Check the proofs

From the parent directory containing the Lake project, using Lean and Mathlib 4.37.1, run

```sh
lake build Check
lake env bash FiveRows/check.sh
```

The main declarations are `Five.weighted`, `Five.second`, `Five.equality` and `Five.equality_vectors`. The script compiles the eight modules in isolation and prints axiom dependencies. These additions are separate from the original paper's external checks.

AI systems developed and checked the argument, formalization and exposition under Sinity's direction. No human review is claimed.
