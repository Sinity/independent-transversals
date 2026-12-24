module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic

/-! The theorems of `Check.lean` without proofs, for Comparator. -/

/-! ### Definitions, the same as in `ThreeRows/Statement.lean` -/

@[expose] public section

/-!
# Choices without conflict in three and four rows: definitions and statements

There are `n` rows; `V i` is the finite set of labels of row `i`, and `⟨i, v⟩` is the label `v` of
row `i`. Every label has a weight `μ ⟨i, v⟩`. Two labels of different rows are in conflict if they
are adjacent in the graph `G`; edges inside a row play no role. A choice `x` takes one label `x i`
from each row, and its weight is the product of the weights of its labels.

The definitions use Mathlib only. The statements are the propositions at the end of this file; they
are proved in `Check.lean`.
-/

namespace ThreeRows

open Finset
open scoped Classical

universe u

variable {n : ℕ} {V : Fin n → Type u} [∀ i, Fintype (V i)]

/-! ### Rows -/

/-- `m_i`, the total weight of row `i`. -/
noncomputable def rowWeight (μ : (Σ i, V i) → ℝ) (i : Fin n) : ℝ := ∑ v, μ ⟨i, v⟩

/-- `a_i = 2 - m_i`, the deficit of row `i`. -/
noncomputable def deficit (μ : (Σ i, V i) → ℝ) (i : Fin n) : ℝ := 2 - rowWeight μ i

/-- `A`, the sum of all deficits. -/
noncomputable def totalDeficit (μ : (Σ i, V i) → ℝ) : ℝ := ∑ i, deficit μ i

/-! ### Conflicts -/

/-- The total weight of the labels in conflict with the label `v`. -/
noncomputable def degree (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) (v : Σ i, V i) : ℝ :=
  ∑ w with w.1 ≠ v.1 ∧ G.Adj v w, μ w

/-- `e`, the total weight of the conflicts. A conflict has the product of the weights of its two
labels as its weight, and is counted once, with the label of the earlier row first. -/
noncomputable def conflictWeight (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) : ℝ :=
  ∑ p : (Σ i, V i) × (Σ i, V i) with p.1.1 < p.2.1 ∧ G.Adj p.1 p.2, μ p.1 * μ p.2

/-- `e_i`, the total weight of the conflicts that have a label in row `i`. -/
noncomputable def rowConflict (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) (i : Fin n) : ℝ :=
  ∑ v, μ ⟨i, v⟩ * degree G μ ⟨i, v⟩

/-- `c_i = m_i - e_i`, the unused degree of row `i`. -/
noncomputable def unused (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) (i : Fin n) : ℝ :=
  rowWeight μ i - rowConflict G μ i

/-! ### Choices -/

/-- The choice `x` has no conflict. -/
def IsFree (G : SimpleGraph (Σ i, V i)) (x : ∀ i, V i) : Prop :=
  ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩

/-- `Z`, the total weight of the choices without conflict. -/
noncomputable def freeWeight (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) : ℝ :=
  ∑ x : ∀ i, V i with IsFree G x, ∏ i, μ ⟨i, x i⟩

/-- The number of conflicts in the choice `x`. -/
noncomputable def conflicts (G : SimpleGraph (Σ i, V i)) (x : ∀ i, V i) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ G.Adj ⟨p.1, x p.1⟩ ⟨p.2, x p.2⟩}

/-- `X`, the sum over all choices of the weight times the number of conflicts beyond the first. The
subtraction is that of natural numbers: `0 - 1 = 0`. -/
noncomputable def excess (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) : ℝ :=
  ∑ x : ∀ i, V i, (∏ i, μ ⟨i, x i⟩) * (conflicts G x - 1 : ℕ)

/-! ### Statements -/

/-- The assumptions on the weights: they are not negative, no row weighs more than `2`, the deficits
add up to at most `2`, and every label of positive weight has conflicts of total weight at most `1`.
-/
structure Admissible (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ μ v
  deficit_nonneg : ∀ i, 0 ≤ deficit μ i
  totalDeficit_le : totalDeficit μ ≤ 2
  degree_le : ∀ v, 0 < μ v → degree G μ v ≤ 1

/-- **Three rows, identity**: `Z = (2 - A) (4 - A - e) + ∑ a_i c_i - a_0 a_1 a_2 + X`, for arbitrary
real weights; and `X ≥ 0` if no weight is negative. -/
def ThreeRowIdentity : Prop :=
  ∀ (V : Fin 3 → Type u) [∀ i, Fintype (V i)] (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ),
    freeWeight G μ =
        (2 - totalDeficit μ) * (4 - totalDeficit μ - conflictWeight G μ)
          + ∑ i, deficit μ i * unused G μ i - ∏ i, deficit μ i + excess G μ ∧
      ((∀ v, 0 ≤ μ v) → 0 ≤ excess G μ)

/-- **Three rows, main theorem**: if `e ≤ 3 - A`, then
`Z ≥ (2 - A) (4 - A - e) + min (a_0, a_1, a_2) A / 2`. -/
def ThreeRowBound : Prop :=
  ∀ (V : Fin 3 → Type u) [∀ i, Fintype (V i)] (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ),
    Admissible G μ → conflictWeight G μ ≤ 3 - totalDeficit μ →
      (2 - totalDeficit μ) * (4 - totalDeficit μ - conflictWeight G μ)
          + min (deficit μ 0) (min (deficit μ 1) (deficit μ 2)) * totalDeficit μ / 2
        ≤ freeWeight G μ

/-- The condition `e ≤ n - A` is the same as `C ≥ A`, where `C = ∑ c_i`. -/
def SurplusCondition : Prop :=
  ∀ (n : ℕ) (V : Fin n → Type u) [∀ i, Fintype (V i)] (G : SimpleGraph (Σ i, V i))
    (μ : (Σ i, V i) → ℝ),
    conflictWeight G μ ≤ n - totalDeficit μ ↔ totalDeficit μ ≤ ∑ i, unused G μ i

/-- **(U+) for `n` rows and deficits of sum at most `r`**: if `e ≤ n - A`, then
`Z ≥ (2 - A) (n + 1 - A - e)`. -/
def UPlus (n : ℕ) (r : ℝ) : Prop :=
  ∀ (V : Fin n → Type u) [∀ i, Fintype (V i)] (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ),
    Admissible G μ → totalDeficit μ ≤ r → conflictWeight G μ ≤ n - totalDeficit μ →
      (2 - totalDeficit μ) * (n + 1 - totalDeficit μ - conflictWeight G μ) ≤ freeWeight G μ

/-- **(U) for three rows, if `e ≤ 3 - A`**: `Z ≥ (2 - A) (1 + (3 - A - e) / 2)`. -/
def ThreeRowU : Prop :=
  ∀ (V : Fin 3 → Type u) [∀ i, Fintype (V i)] (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ),
    Admissible G μ → conflictWeight G μ ≤ 3 - totalDeficit μ →
      (2 - totalDeficit μ) * (1 + (3 - totalDeficit μ - conflictWeight G μ) / 2) ≤ freeWeight G μ

/-- **From `n` to `n + 1` rows**: suppose (U+) holds for `n ≥ 1` rows and deficits of sum at most
`1`. Then for `N = n + 1` rows of weight `2`, with `s` the least unused degree of a row, `Z ≥ (2 +
s) (N + 1 - e - s / 2) ≥ 2 + 2 (N - e)`. -/
def FullRowStep : Prop :=
  ∀ n : ℕ, 1 ≤ n → UPlus.{u} n 1 →
    ∀ (V : Fin (n + 1) → Type u) [∀ i, Fintype (V i)] (G : SimpleGraph (Σ i, V i))
      (μ : (Σ i, V i) → ℝ), Admissible G μ → (∀ i, rowWeight μ i = 2) →
      ∀ p, (∀ i, unused G μ p ≤ unused G μ i) →
        (2 + unused G μ p) * ((n + 1 : ℕ) + 1 - conflictWeight G μ - unused G μ p / 2)
            ≤ freeWeight G μ ∧
          2 + 2 * ((n + 1 : ℕ) - conflictWeight G μ) ≤
            (2 + unused G μ p) * ((n + 1 : ℕ) + 1 - conflictWeight G μ - unused G μ p / 2)

/-- **Four full rows**: if every row has weight `2`, then `Z ≥ 2 + 2 (4 - e)`. -/
def FourRowBound : Prop :=
  ∀ (V : Fin 4 → Type u) [∀ i, Fintype (V i)] (G : SimpleGraph (Σ i, V i)) (μ : (Σ i, V i) → ℝ),
    Admissible G μ → (∀ i, rowWeight μ i = 2) →
      2 + 2 * (4 - conflictWeight G μ) ≤ freeWeight G μ

/-- **Four rows, counting**: four rows of `2 d` labels, every label adjacent to at most `d` labels
of other rows, `E` edges between different rows. Then `d² Z ≥ (10 d² - 2 E) d⁴` in integers, where
`Z` is the number of choices without conflict. -/
def FourRowCount : Prop :=
  ∀ (d : ℕ) (V : Fin 4 → Type u) [∀ i, Fintype (V i)] (G : SimpleGraph (Σ i, V i)),
    (∀ i, Fintype.card (V i) = 2 * d) →
    (∀ v : Σ i, V i, #{w : Σ i, V i | w.1 ≠ v.1 ∧ G.Adj v w} ≤ d) →
      (10 * d ^ 2 - 2 * #{p : (Σ i, V i) × (Σ i, V i) | p.1.1 < p.2.1 ∧ G.Adj p.1 p.2} : ℤ) * d ^ 4
        ≤ d ^ 2 * #{x : ∀ i, V i | IsFree G x}

end ThreeRows

end

/-! ### Statements -/

public section

universe u

theorem three_row_identity : ThreeRows.ThreeRowIdentity.{u} := by
  sorry

theorem surplus_condition : ThreeRows.SurplusCondition.{u} := by
  sorry

theorem three_row_bound : ThreeRows.ThreeRowBound.{u} := by
  sorry

theorem three_row_u_plus : ThreeRows.UPlus.{u} 3 2 := by
  sorry

theorem three_row_u : ThreeRows.ThreeRowU.{u} := by
  sorry

theorem full_row_step : ThreeRows.FullRowStep.{u} := by
  sorry

theorem four_row_bound : ThreeRows.FourRowBound.{u} := by
  sorry

theorem four_row_count : ThreeRows.FourRowCount.{u} := by
  sorry
