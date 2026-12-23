module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The function `s log s / (1 - s)`

It is strictly convex on `[0, 1)`, so it lies above its tangents. The slope of the tangents is
negative.
-/

@[expose] public section

open Real Set

namespace ClearRows

/-- The derivative of `s log s / (1 - s)`. -/
noncomputable def slope (s : ℝ) : ℝ := (log s + 1 - s) / (1 - s) ^ 2

lemma hasDerivAt_cost {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    HasDerivAt (fun s ↦ s * log s / (1 - s)) (slope s) s := by
  have h2 : 1 - s ≠ 0 := by linarith
  have h3 := (((hasDerivAt_id s).mul (hasDerivAt_log h0.ne')).div
    ((hasDerivAt_id s).const_sub 1) h2)
  refine h3.congr_deriv ?_
  simp only [slope, id, Pi.mul_apply]
  field_simp
  ring

lemma hasDerivAt_slope {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    HasDerivAt slope ((s⁻¹ - s + 2 * log s) / (1 - s) ^ 3) s := by
  have h2 : 1 - s ≠ 0 := by linarith
  have h3 := (((hasDerivAt_log h0.ne').add_const 1).sub (hasDerivAt_id s)).div
    (((hasDerivAt_id s).const_sub 1).pow 2) (pow_ne_zero 2 h2)
  refine h3.congr_deriv ?_
  simp only [id, Pi.sub_apply, Pi.pow_apply]
  field_simp
  ring

lemma two_mul_log_lt {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < s⁻¹ - s + 2 * log s := by
  have h2 := self_lt_sinh_iff.mpr (neg_pos.mpr (log_neg h0 h1))
  rw [sinh_eq, neg_neg, exp_neg, exp_log h0] at h2
  linarith

lemma strictConvexOn_cost : StrictConvexOn ℝ (Ioo 0 1) fun s ↦ s * log s / (1 - s) := by
  have hmono : StrictMonoOn slope (Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun s hs ↦ (hasDerivAt_slope hs.1 hs.2).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Ioo] at hs
    rw [(hasDerivAt_slope hs.1 hs.2).deriv]
    exact div_pos (two_mul_log_lt hs.1 hs.2) (pow_pos (sub_pos.mpr hs.2) 3)
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1)
    (fun s hs ↦ (hasDerivAt_cost hs.1 hs.2).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  exact hmono.congr fun s hs ↦ (hasDerivAt_cost hs.1 hs.2).deriv.symm

lemma slope_neg {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : slope q < 0 :=
  div_neg_of_neg_of_pos (by linarith [log_lt_sub_one_of_pos h0 h1.ne])
    (pow_pos (sub_pos.mpr h1) 2)

/-- **The tangent at `q`**, for `0 ≤ s < 1`. -/
theorem tangent_lt {q s : ℝ} (h0 : 0 < q) (h1 : q < 1) (hs0 : 0 ≤ s) (hs1 : s < 1) (hs : s ≠ q) :
    q * log q / (1 - q) + slope q * (s - q) < s * log s / (1 - s) := by
  have hd := hasDerivAt_cost h0 h1
  rcases hs0.eq_or_lt with rfl | hs0
  · have h2 : q * log q / (1 - q) + slope q * (0 - q) =
        q / (1 - q) ^ 2 * (q - 1 - q * log q) := by
      have : 1 - q ≠ 0 := by linarith
      rw [slope]; field_simp; ring
    rw [h2, zero_mul, zero_div]
    refine mul_neg_of_pos_of_neg (div_pos h0 (pow_pos (sub_pos.mpr h1) 2)) ?_
    have h3 := log_lt_sub_one_of_pos (inv_pos.mpr h0) (inv_ne_one.mpr h1.ne)
    rw [log_inv] at h3
    have h4 := mul_lt_mul_of_pos_left h3 h0
    rw [mul_sub, mul_inv_cancel₀ h0.ne'] at h4
    linarith
  rcases hs.lt_or_gt with hlt | hlt
  · have h2 := strictConvexOn_cost.slope_lt_of_hasDerivAt ⟨hs0, hs1⟩ ⟨h0, h1⟩ hlt hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at h2
    linarith
  · have h2 := strictConvexOn_cost.lt_slope_of_hasDerivAt ⟨h0, h1⟩ ⟨hs0, hs1⟩ hlt hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at h2
    linarith

theorem tangent_le {q s : ℝ} (h0 : 0 < q) (h1 : q < 1) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    q * log q / (1 - q) + slope q * (s - q) ≤ s * log s / (1 - s) := by
  rcases eq_or_ne s q with rfl | h
  · simp
  · exact (tangent_lt h0 h1 hs0 hs1 h).le

/-- The chord of the logarithm between `s` and `1`. -/
theorem mul_log_div_le {m s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hm : 0 ≤ m) (hms : m ≤ 1 - s) :
    m * (log s / (1 - s)) ≤ log (1 - m) := by
  have h1 : 0 < 1 - s := sub_pos.mpr hs1
  have h2 := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr hs0) (mem_Ioi.mpr one_pos)
    (div_nonneg hm h1.le) (sub_nonneg.mpr ((div_le_one h1).mpr hms)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, log_one, mul_zero, add_zero, mul_one] at h2
  have h3 : m / (1 - s) * s + (1 - m / (1 - s)) = 1 - m := by field_simp; ring
  rw [h3] at h2
  calc _ = m / (1 - s) * log s := by ring
    _ ≤ _ := h2

end ClearRows
