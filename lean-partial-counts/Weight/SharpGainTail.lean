import Weight.Gain
import Weight.SharpGainRates

/-!
# Avoidance with separate spare and split charges

This adapts the proof of `Weight.split_avoid` from the total-weight
formalization. The expansion and the bound for the quadratic coefficient
are unchanged. We retain more of its slack, and sum the tail starting
with the first positive degree. The larger spare charge uses the resulting
bound for the total without replacing it by a uniform constant.
-/

open Finset Function FreeLabel NTCoeff Neutral
open scoped Classical

namespace Weight.Sharp

/-- A lower bound for the retained fraction of the quadratic allowance. -/
theorem splitPoly_le {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    splitPoly r * (2-r^2) ≤ slack r * (2-3*r^2) := by
  have hq : 0 < 1 + r^2 + r^4 := by positivity
  have ha : 0 < 1 - r^2 := by nlinarith
  have hL : r/(1-r^2) ≤ 2/3 := by rw [div_le_iff₀ ha]; nlinarith
  have hL0 : 0 < r/(1-r^2) := by positivity
  set L := r/(1-r^2) with hLd
  have hd := del_pos hr 2
  have t : L^3/60/(1-L/6) ≤ L^3*(3/160) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_pos hL0 3).le (sub_nonneg.mpr hL)]
  have low : (1-r)^2 - ((1-r)+del r 2)*r^2 - 2*(1+r^2)*del r 2 - (((1-r)+del r 2)*r^3 + (1-r)^3)*(L/3) -
      (((1-r)+del r 2)*r^5 + (1-r)^5)*(L^3*(3/160)) ≤ slack r := by
    have a1 : 0 ≤ ((1-r)+del r 2)*r^5 + (1-r)^5 := by
      have : 0 < 1-r := by linarith
      positivity
    have := mul_le_mul_of_nonneg_left t a1
    have e : r*(2 * ((1+r^2)/r * del r 2)) = 2*(1+r^2)*del r 2 := by field_simp
    unfold slack quad
    rw [e]
    linarith
  have h3 : 0 < 2-3*r^2 := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right low h3.le)
  rw [del_two hr, hLd]
  have hw : 0 < W r := hq
  have he : (1-r)^2 - ((1-r)+r^5/(1+r^2+r^4))*r^2 - 2*(1+r^2)*(r^5/(1+r^2+r^4)) -
      (((1-r)+r^5/(1+r^2+r^4))*r^3 + (1-r)^3)*(r/(1-r^2)/3) -
      (((1-r)+r^5/(1+r^2+r^4))*r^5 + (1-r)^5)*((r/(1-r^2))^3*(3/160)) =
        T r / (W r*(1-r^2)^3) := by
    unfold T W
    field_simp
  rw [he, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [slack_cert hr h2]

/-- From index one, the factorial contraction includes a factor at least two. -/
theorem first_tail {ι : Type*} [DecidableEq ι] {A : Finset ι}
    {u : ι → ℝ} {w : Finset ι → ℝ} {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2)
    (hu : ∀ i ∈ A, 0 ≤ u i) (hs : ∑ i ∈ A, u i ≤ 1)
    (hw : ∀ B ⊆ A, 0 ≤ w B)
    (hq : ∀ B ⊆ A, ∀ i ∈ A, i ∉ B → w (insert i B) ≤ r/(1-r^2) * w B) :
    (2-3*r^2) * poly A u w r ≤ (2-r^2) * w ∅ := by
  have hz : 0 < 1-r^2 := by nlinarith
  have hM : 0 < r/(1-r^2) := by positivity
  let c := coeff A u w
  have hc (j : ℕ) : 0 ≤ c j := coeff_nonneg hu hw j
  have hcon (j : ℕ) : ((j:ℝ)+1) * c (j+1) ≤ r/(1-r^2) * c j :=
    contraction hu hs hw hM.le hq j
  have h0 : c 0 = w ∅ := by simp [c, coeff]
  have h1 := hcon 0
  norm_num [h0] at h1
  have hg := geom_part (f := fun j => c j * r^j) (q := r/(1-r^2)*r/2) (k := 1)
    (N := #A+3) (fun j => mul_nonneg (hc j) (by positivity)) (fun j hj => by
      have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
      have h : 2*c (j+1) ≤ r/(1-r^2) * c j :=
        (mul_le_mul_of_nonneg_right (by linarith) (hc (j+1))).trans (hcon j)
      have := mul_le_mul_of_nonneg_right h (pow_pos hr (j+1)).le
      rw [pow_succ r j] at this ⊢
      linarith only [this]) (by omega)
  apply geometric hr h2
  rw [poly_eq, ← sum_range_add_sum_Ico _ (show 1 ≤ #A+3 by omega)]
  change (1-r/(1-r^2)*r/2)*((∑ j ∈ range 1, c j * r^j) +
    (∑ j ∈ Ico 1 (#A+3), c j * r^j) - w ∅) ≤ _
  rw [sum_range_one, h0, pow_zero, mul_one, add_sub_cancel_left]
  rw [pow_one] at hg
  exact hg.trans ((mul_le_mul_of_nonneg_right h1 hr.le).trans (le_of_eq (by ring)))

end Weight.Sharp
