module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# Systems of rows with conflicts

The label `v` of the row `i` is the pair `(i, v)`. It has the weight `μ i v`, and the conflicts are
the edges of a graph on these pairs. A choice `x` takes the label `x i` in each row `i`,
independently.

* `load`: the weight of the labels of a row that are in conflict with a given label.
* `free`, `excess`: the probability that a row is clear, and the sum of `free i - 1 / 2`.
* `weight`: the sum of `μ i u * μ k v` over the ordered pairs of labels that are adjacent, so every
  conflict is counted twice.
* `System`: all loads are at most `1 / 2`.
-/

@[expose] public section

namespace ClearSets

open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V]

/-- The weight of the labels of the row `k` that are in conflict with the label `p`. -/
noncomputable def load (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (p : I × V) (k : I) : ℝ :=
  ∑ v, if G.Adj p (k, v) then μ k v else 0

/-- The probability that the row `i` is clear. -/
noncomputable def free (μ : I → V → ℝ) (G : SimpleGraph (I × V)) (i : I) : ℝ :=
  ∑ u, μ i u * ∏ k, (1 - load μ G (i, u) k)

/-- The sum of the probabilities that the rows are clear, minus half the number of rows. -/
noncomputable def excess (μ : I → V → ℝ) (G : SimpleGraph (I × V)) : ℝ :=
  ∑ i, (free μ G i - 1 / 2)

/-- The weight of all conflicts. Each conflict is counted twice. -/
noncomputable def weight (μ : I → V → ℝ) (G : SimpleGraph (I × V)) : ℝ :=
  ∑ p : I × V, ∑ q : I × V, if G.Adj p q then μ p.1 p.2 * μ q.1 q.2 else 0

/-- A system of rows in which all loads are at most `1 / 2`. -/
structure System (μ : I → V → ℝ) (G : SimpleGraph (I × V)) : Prop where
  nonneg : ∀ i v, 0 ≤ μ i v
  sum_one : ∀ i, ∑ v, μ i v = 1
  row_ne : ∀ p q, G.Adj p q → p.1 ≠ q.1
  sum_load : ∀ p, ∑ k, load μ G p k ≤ 1 / 2

end ClearSets
