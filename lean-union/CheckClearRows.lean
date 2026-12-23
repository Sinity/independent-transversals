module

public import ClearRows
import CheckFreeSets

/-!
# The verified statements on rows without a conflict, from Mathlib definitions only

The rows are the elements of `I`, and `μ i v` is the probability of the label `v` in the row `i`.
Conflicts are the edges of the graph `G` on the pairs `(i, v)`, and they are between different rows.
The assumption `union` says: for every conflict `p q`, the labels in conflict with `p` or with `q`
have total weight at most `1`. A choice `x` takes one label from each row, independently, and
`clearRows G x` is the number of rows whose label is in conflict with no other chosen label.

* `clear_rows_le`: for `n ≥ 2` rows, the mean of `clearRows G` is at least
  `n * (1 - 1 / n) ^ (n - 1)`.
* `clear_rows_eq_iff`: equality holds if and only if there are `n` equal classes. For `n = 2` the
  condition `EqualClasses` only says that every label is in conflict with weight `1 / 2` in the
  other row.
-/

@[expose] public section

namespace ClearRowsCheck

open Finset
open scoped Classical

variable {I V : Type*} [Fintype I] [Fintype V]

/-- The number of rows whose label is in conflict with no other chosen label. -/
noncomputable def clearRows (G : SimpleGraph (I × V)) (x : I → V) : ℕ :=
  #{i | ∀ j, ¬ G.Adj (i, x i) (j, x j)}

/-- There are `n` equal classes: every label of positive weight is in conflict with weight `1 / n`
in each other row, and conflict is transitive between labels of positive weight in different
rows. -/
def EqualClasses (μ : I → V → ℝ) (G : SimpleGraph (I × V)) : Prop :=
  (∀ i j, i ≠ j → ∀ a, 0 < μ i a → ∑ b with G.Adj (i, a) (j, b), μ j b = 1 / Fintype.card I) ∧
  ∀ i j k a b c, j ≠ k → 0 < μ i a → 0 < μ j b → 0 < μ k c →
    G.Adj (i, a) (j, b) → G.Adj (i, a) (k, c) → G.Adj (j, b) (k, c)

variable (μ : I → V → ℝ) (nonneg : ∀ i v, 0 ≤ μ i v) (sum_one : ∀ i, ∑ v, μ i v = 1)
  (G : SimpleGraph (I × V)) (row_ne : ∀ p q, G.Adj p q → p.1 ≠ q.1)
  (union : ∀ p q, G.Adj p q → ∑ r with G.Adj p r ∨ G.Adj q r, μ r.1 r.2 ≤ 1)

include nonneg sum_one row_ne union in
/-- **The bound.** -/
theorem clear_rows_le (hn : 2 ≤ Fintype.card I) :
    Fintype.card I * (1 - 1 / Fintype.card I : ℝ) ^ (Fintype.card I - 1) ≤
      ∑ x : I → V, (∏ i, μ i (x i)) * (clearRows G x : ℝ) := by
  unfold clearRows
  rw [ClearRows.sum_clear_eq (nonneg := nonneg) (sum_one := sum_one) (row_ne := row_ne)]
  exact (ClearRows.le_int_clear (FreeSetsCheck.union_ofGraph μ nonneg sum_one G row_ne union) hn).1

include nonneg sum_one row_ne union in
/-- **Equality.** -/
theorem clear_rows_eq_iff (hn : 2 ≤ Fintype.card I) :
    ∑ x : I → V, (∏ i, μ i (x i)) * (clearRows G x : ℝ) =
      Fintype.card I * (1 - 1 / Fintype.card I : ℝ) ^ (Fintype.card I - 1) ↔
    EqualClasses μ G := by
  unfold clearRows
  rw [ClearRows.sum_clear_eq (nonneg := nonneg) (sum_one := sum_one) (row_ne := row_ne),
    ← show _ ↔ EqualClasses μ G from FreeSetsCheck.classes_iff μ nonneg sum_one G row_ne]
  have h := FreeSetsCheck.union_ofGraph μ nonneg sum_one G row_ne union
  exact ⟨(ClearRows.le_int_clear h hn).2, ClearRows.int_clear_of_classes⟩

end ClearRowsCheck

#print axioms ClearRowsCheck.clear_rows_le
#print axioms ClearRowsCheck.clear_rows_eq_iff
