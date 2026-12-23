module

public import ClearSets.FourRows.Goal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The polynomial for at least 28 rows

For `n = 28 + t` rows, `Phi.large` is `16 * (n - H) * (n - 1 - H) * (n - 2 - H) * (n - 3 - H)` minus
`4 * n * (n - 2 * H) ^ 2 * ∑ i, h i * (h i - 1)`.
-/

@[expose] public section

open Finset

namespace ClearSets.FourRows

namespace Phi

/-- A multiple. -/
def smul (c : Nat) (φ : Phi) : Phi where
  base := φ.base.map (Coeff.smul c)
  stars := φ.stars.map fun A ↦ A.map (Coeff.smul c)

/-- The polynomial for `28 + t` rows. -/
def large : Phi where
  base := [[7862400, 1188896, 67376, 1696, 16], [-1188896, -134752, -5088, -64], [67376, 5088, 96],
    [-1696, -64], [16]]
  stars := [[[-87808, -9408, -336, -4], [12544, 896, 16], [-448, -16]]]

end Phi

lemma horner_smul (c : ℕ) (t H : ℝ) (A : List Coeff) :
    horner t H (A.map (Coeff.smul c)) = c * horner t H A := by
  induction A with
  | nil => simp [horner]
  | cons a A ih =>
    rw [List.map_cons, horner, horner, ih, Coeff.eval_smul]
    push_cast
    ring

variable {I : Type*} [Fintype I]

lemma starValue_smul (c : ℕ) (t : ℝ) (h : I → ℝ) (r : ℕ) (As : List (List Coeff)) :
    starValue t h r (As.map fun A ↦ A.map (Coeff.smul c)) = c * starValue t h r As := by
  induction As generalizing r with
  | nil => simp [starValue]
  | cons A As ih => rw [List.map_cons, starValue, starValue, ih, horner_smul]; ring

lemma Phi.value_smul (c : ℕ) (φ : Phi) (t : ℝ) (h : I → ℝ) :
    (φ.smul c).value t h = c * φ.value t h := by
  rw [Phi.value, Phi.value, Phi.smul, horner_smul, starValue_smul]
  ring

variable {V : Type*} [Fintype V] {S : System I V}

/-- The bound for one choice of labels. -/
lemma large_le {t : ℝ} (hn : (Fintype.card I : ℝ) = 28 + t) (hI : 4 ≤ Fintype.card I) (c : ℕ)
    (x : I → V) : (Phi.large.smul c).value t (hits S x) ≤ 16 * c * quadruples (free S x) := by
  have h := quadruples_ge (S := S) hI x hn.symm rfl
  have e : Phi.large.value t (hits S x) ≤ 16 * quadruples (free S x) := by
    refine le_trans (le_of_eq ?_) h
    have two (y : ℝ) : fall 2 y = y * (y - 1) := by simp [fall, prod_range_succ]
    simp only [Phi.value, Phi.large, horner, starValue, Coeff.eval, two]
    push_cast
    ring
  rw [Phi.value_smul]
  linarith [mul_le_mul_of_nonneg_left e c.cast_nonneg]

end ClearSets.FourRows
