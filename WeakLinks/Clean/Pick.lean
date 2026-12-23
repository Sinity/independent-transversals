module

public import WeakLinks.Clean.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The picks of one batch

The laws of the picks, the probability that a point is hit, and the bound for the factors after the
batch.
-/

@[expose] public noncomputable section

namespace WeakLinks.Sample

open Finset Real ProductLaw
open scoped Classical

variable {B V : Type} [Fintype B] [Fintype V] {m : ℕ} {X : Sample B V m} {k K : ℕ} {U η : ℝ}
  {col : B → ℕ} {j : ℕ} {O : Finset B} {M : V → ℝ}

/-- Every point has about its share of neighbours of each colour. -/
def Balanced (X : Sample B V m) (col : B → ℕ) (K : ℕ) (η : ℝ) : Prop :=
  ∀ p l, (#(X.nbrs col l p) : ℝ) ≤ (X.θ p + 2 * η) * m / (2 * K)

theorem one_third_le_level (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j ≤ K) : 1 / 3 ≤ level η K j := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp [level]
    norm_num
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1 : (j : ℝ) / K ≤ 1 := (div_le_one hK').mpr (Nat.cast_le.mpr hj)
  have h2 : level η K j = 1 - (1 + 6 * η) / 2 * (j / K) := by
    unfold level
    field_simp
  have h3 : (0 : ℝ) ≤ j / K := by positivity
  rw [h2]
  nlinarith

theorem level_le_one (hη : 0 ≤ η) : level η K j ≤ 1 :=
  sub_le_self _ (by positivity)

theorem level_succ (hK : 0 < K) (hl : level η K j ≠ 0) :
    level η K (j + 1) = level η K j * (1 - (1 + 6 * η) / (2 * K * level η K j)) := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [mul_sub, mul_one, mul_div_assoc', mul_comm (level η K j), mul_div_mul_right _ _ hl]
  unfold level
  push_cast
  ring

omit [Fintype B] in
theorem mean_one (hm : 0 < m) (β : B) : mean (fun _ : B × Fin m ↦ 1) β = 1 := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [mean, hm']

omit [Fintype B] in
theorem mass_nonneg (h : ∀ p, 0 ≤ M p) (c : B × Fin m) : 0 ≤ X.mass M c :=
  prod_nonneg fun p _ ↦ h p

namespace Inv

variable (h : X.Inv col j O M k K η)
include h

omit [Fintype B] in
/-- The average of the products is close to `1`. -/
theorem abs_mean_sub_one_le (hη : 0 ≤ η) (hj : j ≤ K) (hm : 0 < m) (β : B) :
    |Sample.mean (X.mass M) β - 1| ≤ η := by
  have h1 := h.mean β 0
  simp only [test, Matrix.cons_val_zero, mul_one, mean_one hm] at h1
  refine h1.trans ?_
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right hη (div_le_one_of_le₀ (Nat.cast_le.mpr hj) (Nat.cast_nonneg K))

omit [Fintype B] in
theorem mean_pos (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j ≤ K) (hm : 0 < m) (β : B) :
    0 < Sample.mean (X.mass M) β := by
  have h1 := (abs_le.mp (h.abs_mean_sub_one_le hη hj hm β)).1
  linarith

omit [Fintype B] in
theorem density_nonneg (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j ≤ K) (hm : 0 < m)
    (c : B × Fin m) : 0 ≤ X.density M c :=
  div_nonneg (mass_nonneg h.nonneg c) (h.mean_pos hη hη' hj hm c.1).le

omit [Fintype B] in
theorem isLaws_pick (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j ≤ K) (hm : 0 < m) :
    IsLaws (X.pick col j M) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun β t ↦ ?_, fun β ↦ ?_⟩
  · unfold pick
    split_ifs
    · exact div_nonneg (h.density_nonneg hη hη' hj hm _) hm'.le
    · positivity
  · by_cases hβ : col β = j
    · simp only [pick, ite_eq_left hβ, density]
      rw [← sum_div, ← sum_div, div_right_comm]
      exact div_self (h.mean_pos hη hη' hj hm β).ne'
    · simp only [pick, ite_eq_right hβ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_one_div_cancel hm'.ne'

theorem factor_le (hX : X.Clean k U η) (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j ≤ K) (p : V) :
    M p ≤ (level η K j)⁻¹ := by
  have hl := one_third_le_level hη hη' hj
  refine (h.le p).trans ?_
  rw [← rpow_neg_one]
  refine rpow_le_rpow_of_exponent_ge (by linarith) (level_le_one hη) (neg_le_neg ?_)
  exact div_le_one_of_le₀ (by linarith [hX.θ_le_one p]) (by positivity)

/-- The probability that a point is hit. -/
theorem prob_hit_le (hX : X.Clean k U η) (hcol : X.Balanced col K η) (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 18) (hj : j < K) (hm : 0 < m) (p : V) :
    ∑ z ∈ X.nbrs col j p, X.density M (X.home z) / m ≤
      (X.θ p + 6 * η) / (2 * K * level η K j) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr (j.zero_le.trans_lt hj)
  have hl : 0 < level η K j := by linarith [one_third_le_level hη hη' hj.le]
  have h1 : ∀ z ∈ X.nbrs col j p, X.density M (X.home z) / m ≤
      (∏ q ∈ (X.points (X.home z)).erase z, M q) * ((level η K j)⁻¹ / (1 - η) / m) := by
    intro z _
    have hz : z ∈ X.points (X.home z) := mem_filter.mpr ⟨mem_univ z, rfl⟩
    rw [density, mass, ← mul_prod_erase _ _ hz, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hm'.le
    rw [mul_comm, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun q _ ↦ h.nonneg q)
    exact div_le_div₀ (inv_pos.mpr hl).le (h.factor_le hX hη hη' hj.le z) (by linarith)
      (by linarith [(abs_le.mp (h.abs_mean_sub_one_le hη hj.le hm (X.home z).1)).1])
  have h2 : (j : ℝ) / K ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hj.le) hK'.le
  have h3 : ∑ z ∈ X.nbrs col j p, ∏ q ∈ (X.points (X.home z)).erase z, M q ≤
      (X.θ p + 4 * η) * m / (2 * K) := by
    refine ((h.link p j le_rfl).trans (add_le_add (hcol p j)
      (mul_le_of_le_one_left (by positivity) h2))).trans_eq ?_
    field_simp
    ring
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right h3 (div_nonneg (div_nonneg (inv_pos.mpr hl).le
    (by linarith)) hm'.le)).trans ?_
  have h4 : (X.θ p + 4 * η) * m / (2 * K) * ((level η K j)⁻¹ / (1 - η) / m) =
      (X.θ p + 4 * η) / (1 - η) / (2 * K * level η K j) := by
    have : 1 - η ≠ 0 := by linarith
    field_simp
  rw [h4]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [hX.θ_le_one p, hX.θ_nonneg p]

end Inv

theorem prob_apply_eq (hpick : IsLaws (X.pick col j M)) (c : B × Fin m) :
    prob (X.pick col j M) (fun x ↦ x c.1 = c.2) = X.pick col j M c.1 c.2 := by
  have h := expect_apply hpick c.1 fun t : Fin m ↦ if t = c.2 then (1 : ℝ) else 0
  refine (congrArg (ProductLaw.expect _) (funext fun x ↦ ?_)).trans (h.trans ?_)
  · by_cases hx : x c.1 = c.2 <;> simp [hx]
  · simp

theorem Inv.prob_hit (h : X.Inv col j O M k K η) (hX : X.Clean k U η)
    (hcol : X.Balanced col K η) (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j < K) (hm : 0 < m) (p : V) :
    prob (X.pick col j M) (fun x ↦ X.Hit col j x p) ≤
      (X.θ p + 6 * η) / (2 * K * level η K j) := by
  have hpick := h.isLaws_pick hη hη' hj.le hm
  refine le_trans ((prob_exists_le hpick _ _).trans (sum_le_sum fun z hz ↦ ?_))
    (h.prob_hit_le hX hcol hη hη' hj hm p)
  rw [prob_apply_eq hpick, pick, ite_eq_left (mem_filter.mp hz).2.2]

/-- The probability that a point is not hit, compared with the quotient of the levels. -/
theorem Inv.rpow_le (h : X.Inv col j O M k K η) (hX : X.Clean k U η)
    (hcol : X.Balanced col K η) (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j < K) (hm : 0 < m) (p : V) :
    (1 - (1 + 6 * η) / (2 * K * level η K j)) ^ ((X.θ p + 6 * η) / (1 + 6 * η)) ≤
      1 - prob (X.pick col j M) fun x ↦ X.Hit col j x p := by
  have hK : 0 < K := j.zero_le.trans_lt hj
  have hl : 0 < level η K j := by linarith [one_third_le_level hη hη' hj.le]
  have hl' : 0 < level η K (j + 1) := by linarith [one_third_le_level hη hη' (Nat.succ_le_of_lt hj)]
  rw [level_succ hK hl.ne'] at hl'
  have h1 := rpow_one_add_le_one_add_mul_self
    (s := -((1 + 6 * η) / (2 * K * level η K j))) (p := (X.θ p + 6 * η) / (1 + 6 * η))
    (by linarith [pos_of_mul_pos_right hl' hl.le])
    (div_nonneg (by linarith [hX.θ_nonneg p]) (by positivity))
    (div_le_one_of_le₀ (by linarith [hX.θ_le_one p]) (by positivity))
  rw [← sub_eq_add_neg] at h1
  refine h1.trans ?_
  have h2 := h.prob_hit hX hcol hη hη' hj hm p
  have h3 : (X.θ p + 6 * η) / (1 + 6 * η) * -((1 + 6 * η) / (2 * K * level η K j)) =
      -((X.θ p + 6 * η) / (2 * K * level η K j)) := by
    field_simp
  rw [h3]
  linarith

theorem Inv.one_sub_prob_hit_pos (h : X.Inv col j O M k K η) (hX : X.Clean k U η)
    (hcol : X.Balanced col K η) (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j < K) (hm : 0 < m) (p : V) :
    0 < 1 - prob (X.pick col j M) fun x ↦ X.Hit col j x p := by
  have hl : 0 < level η K j := by linarith [one_third_le_level hη hη' hj.le]
  have hl' : 0 < level η K (j + 1) := by linarith [one_third_le_level hη hη' (Nat.succ_le_of_lt hj)]
  rw [level_succ (j.zero_le.trans_lt hj) hl.ne'] at hl'
  exact (rpow_pos_of_pos (pos_of_mul_pos_right hl' hl.le) _).trans_le
    (h.rpow_le hX hcol hη hη' hj hm p)

theorem Inv.nextFactor_nonneg (h : X.Inv col j O M k K η) (hX : X.Clean k U η)
    (hcol : X.Balanced col K η) (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j < K) (hm : 0 < m)
    (x : B → Fin m) (p : V) : 0 ≤ X.nextFactor col j M x p := by
  unfold nextFactor
  split_ifs
  · exact le_rfl
  · exact div_nonneg (h.nonneg p) (h.one_sub_prob_hit_pos hX hcol hη hη' hj hm p).le

theorem Inv.nextFactor_zero_or_one_le (h : X.Inv col j O M k K η) (hX : X.Clean k U η)
    (hcol : X.Balanced col K η) (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j < K) (hm : 0 < m)
    (x : B → Fin m) (p : V) :
    X.nextFactor col j M x p = 0 ∨ 1 ≤ X.nextFactor col j M x p := by
  have h1 := h.one_sub_prob_hit_pos hX hcol hη hη' hj hm p
  have h2 := prob_nonneg (h.isLaws_pick hη hη' hj.le hm) fun x ↦ X.Hit col j x p
  unfold nextFactor
  split_ifs
  · exact .inl rfl
  · rcases h.zero_or_one_le p with h3 | h3
    · exact .inl (by rw [h3, zero_div])
    · exact .inr ((one_le_div₀ h1).mpr (by linarith))

/-- The bound for the factors after the batch. -/
theorem Inv.nextFactor_le (h : X.Inv col j O M k K η) (hX : X.Clean k U η)
    (hcol : X.Balanced col K η) (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hj : j < K) (hm : 0 < m)
    (x : B → Fin m) (p : V) : X.nextFactor col j M x p ≤
      level η K (j + 1) ^ (-((X.θ p + 6 * η) / (1 + 6 * η))) := by
  have hl : 0 < level η K j := by linarith [one_third_le_level hη hη' hj.le]
  have hl' : 0 < level η K (j + 1) := by linarith [one_third_le_level hη hη' (Nat.succ_le_of_lt hj)]
  unfold nextFactor
  split_ifs
  · exact (rpow_pos_of_pos hl' _).le
  · have h1 := h.rpow_le hX hcol hη hη' hj hm p
    rw [level_succ (j.zero_le.trans_lt hj) hl.ne'] at hl' ⊢
    have h2 := pos_of_mul_pos_right hl' hl.le
    rw [mul_rpow hl.le h2.le, div_eq_mul_inv]
    refine mul_le_mul (h.le p) ?_ (inv_nonneg.mpr
      (h.one_sub_prob_hit_pos hX hcol hη hη' hj hm p).le) (rpow_pos_of_pos hl _).le
    rw [rpow_neg h2.le]
    exact inv_anti₀ (rpow_pos_of_pos h2 _) h1

end WeakLinks.Sample
