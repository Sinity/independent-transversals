# The second deletion inequality on forests

This result is part of [*An inequality for deleting one row*](../paper/deleted-rows.pdf): Theorems 1.3 (b) and 2.4.

Sinity · 27 December 2026 · Supplement to [Two inequalities for counting independent transversals](../paper/two-inequalities.pdf), version 2

**Result.** In Question 1 the second inequality holds whenever the graph on the rows is a forest. The number of rows and the masses of individual links need no additional restrictions. Theorem 2.2 of the paper gives the first inequality on forests. The general counting conjecture remains open.

Each row has finitely many labels of nonnegative weights summing to two. Every label conflicts with labels of total weight at most one in the other rows. Two rows are adjacent if there is any conflict between them. For a set of rows $A$, let $Z(A)$ be the sum of products of weights over all conflict-free choices of one label in each row. Write $e_{ij}$ for the sum of products of weights over conflicting pairs between rows $i$ and $j$, with $e_{ii}=0$. Let $E(A)$ sum these link masses once per unordered pair in $A$.

## Adding a leaf

We claim that on a forest

$$Z(A) \ge 2|A|-E(A).$$

The empty choice has weight one and a single row has mass two. For a larger set remove a leaf $l$ and write $p$ for its neighbor. If $l$ is isolated, choose any other row as $p$.

Fix a label $y$ at $p$. The total weight of compatible completions on the old rows, excluding the weight of $y$ itself, is at least one. Indeed, root its tree at $p$, root the other trees arbitrarily and fill parents before children. Each new row encounters at most one previously filled neighbor and has available mass at least one.

Let $r(y)$ be the mass in $l$ blocked by $y$. Adding the leaf multiplies each such old choice by $2-r(y)$. The gain above its old contribution is therefore weighted by $1-r(y)\ge0$. Summing first over completions and then over $y$ gives

$$Z(A)-Z(A\setminus\{l\})\ge\sum_y m(y)(1-r(y))=2-e_{pl}.$$

This proves the claim by induction.

## Summing the reciprocals

For the full set $V$ of $n$ rows, put $Z_r=Z(V\setminus\{r\})$, $x_r=2-\sum_j e_{rj}$ and $\delta=n-E(V)$. The conflict bound gives $x_r\ge0$ and $\sum_r x_r=2\delta$. For $n\ge4$, the claim implies both

$$Z_r\ge n+\delta-x_r,\qquad Z_r\ge n-1,$$

where the second bound uses $E(A)\le |A|$. Therefore

$$(n+\delta)\sum_r\frac1{Z_r}\le n+\sum_r\frac{x_r}{Z_r}\le n+\delta.$$

This proves positivity and the desired bound of one. For fewer rows use Theorem 2.1 of the paper. The reciprocal argument itself only requires the linear bounds on the deletions.

## Verification

The [Lean proof](Forest.lean) uses the paper's [definitions](Definitions.lean). Run the following in this directory with Lean and Mathlib 4.37.1.

```sh
lake build Check
lake env lean Forest.lean
```

The main declaration is `ForestDeletion.second_of_forest`. The two steps are `forest_lower` and `of_linear_bounds`. The file prints the main type and the axioms used. This supplement is separate from the paper's original external verification.

AI systems developed the argument, formalization and exposition under Sinity's direction. No human mathematical review is claimed.
