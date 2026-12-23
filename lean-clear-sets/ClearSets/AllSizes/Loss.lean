module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loss for sets of at most half of the rows

`choose_mul_rpow_le` compares the polynomial `X.choose m` at `n / 2` with `n.choose m / 2 ^ m`. The
logarithm of the quotient is a sum of values of `slope`, which is at most an integral of `slope`,
and this integral is at most `2 * log 2 * c ^ 2`.
-/

@[expose] public section

namespace ClearSets.Loss

open Finset Set

/-- The logarithm of one factor. -/
noncomputable def slope (c : ℝ) : ℝ := Real.log (1 - c) - Real.log (1 - 2 * c)

/-- The integral of `slope` from `0`. -/
noncomputable def area (c : ℝ) : ℝ :=
  (1 - 2 * c) * Real.log (1 - 2 * c) / 2 - (1 - c) * Real.log (1 - c)

lemma continuous_area : Continuous area := by
  have h1 : Continuous fun c : ℝ ↦ (1 - 2 * c) * Real.log (1 - 2 * c) :=
    Real.continuous_mul_log.comp (by fun_prop : Continuous fun c : ℝ ↦ 1 - 2 * c)
  have h2 : Continuous fun c : ℝ ↦ (1 - c) * Real.log (1 - c) :=
    Real.continuous_mul_log.comp (by fun_prop : Continuous fun c : ℝ ↦ 1 - c)
  exact (h1.div_const 2).sub h2

lemma hasDerivAt_area {c : ℝ} (hc : c < 1 / 2) : HasDerivAt area (slope c) c := by
  have a1 : HasDerivAt (fun c : ℝ ↦ 1 - 2 * c) (-2) c := by
    simpa using ((hasDerivAt_id c).const_mul 2).const_sub 1
  have a2 : HasDerivAt (fun c : ℝ ↦ 1 - c) (-1) c := by
    simpa using (hasDerivAt_id c).const_sub 1
  have h1 := (Real.hasDerivAt_mul_log (x := 1 - 2 * c) (by linarith)).comp c a1
  have h2 := (Real.hasDerivAt_mul_log (x := 1 - c) (by linarith)).comp c a2
  refine ((h1.div_const 2).sub h2).congr_deriv ?_
  rw [slope]
  ring

lemma slope_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 1 / 2) : slope a ≤ slope b := by
  have h1 : Real.log ((1 - a) * (1 - 2 * b)) ≤ Real.log ((1 - b) * (1 - 2 * a)) :=
    Real.log_le_log (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [Real.log_mul (by linarith) (by linarith), Real.log_mul (by linarith) (by linarith)] at h1
  rw [slope, slope]
  linarith

/-- A sum of values of `slope` is at most the integral. -/
lemma sum_slope_le {n m : ℕ} (hn : 0 < n) (hm : 2 * m ≤ n) :
    ∑ i ∈ range m, slope (i / n) ≤ n * area (m / n) := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  induction m with
  | zero => simp [area]
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 : (2 * (m + 1) : ℝ) ≤ n := by exact_mod_cast hm
    set x : ℝ := m / n
    set y : ℝ := (m + 1 : ℕ) / n
    have hxy : y - x = 1 / n := by
      simp only [x, y]
      push_cast
      ring
    have hy : y ≤ 1 / 2 := by
      simp only [y]
      rw [div_le_div_iff₀ n0 (by norm_num)]
      push_cast
      linarith
    have hxy' : x ≤ y := by
      have : 0 < 1 / (n : ℝ) := by positivity
      linarith
    have h3 := (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv
      continuous_area.continuousOn (fun c hc ↦ by
        rw [interior_Icc] at hc
        exact (hasDerivAt_area (hc.2.trans_le hy)).differentiableAt.differentiableWithinAt)
      (C := slope x) (fun c hc ↦ by
        rw [interior_Icc] at hc
        rw [(hasDerivAt_area (hc.2.trans_le hy)).deriv]
        exact slope_mono hc.1.le (hc.2.trans_le hy))
      x (left_mem_Icc.mpr hxy') y (right_mem_Icc.mpr hxy') hxy'
    rw [hxy, mul_one_div, div_le_iff₀ n0] at h3
    rw [sum_range_succ]
    linarith

/-- The mean of `slope` on `[0, c]` is at most half of its last value. -/
lemma two_mul_area_le {c : ℝ} (h0 : 0 ≤ c) (hc : c < 1 / 2) : 2 * area c ≤ c * slope c := by
  let f (c : ℝ) : ℝ := c * slope c - 2 * area c
  have hf {c : ℝ} (hc : c < 1 / 2) : HasDerivAt f (c / ((1 - c) * (1 - 2 * c)) - slope c) c := by
    have a1 : HasDerivAt (fun c : ℝ ↦ 1 - 2 * c) (-2) c := by
      simpa using ((hasDerivAt_id c).const_mul 2).const_sub 1
    have a2 : HasDerivAt (fun c : ℝ ↦ 1 - c) (-1) c := by
      simpa using (hasDerivAt_id c).const_sub 1
    have c1 : 1 - c ≠ 0 := by linarith
    have c2 : 1 - 2 * c ≠ 0 := by linarith
    refine (((hasDerivAt_id c).mul ((a2.log c1).sub (a1.log c2))).sub
      ((hasDerivAt_area hc).const_mul 2)).congr_deriv ?_
    simp only [slope, id, Pi.sub_apply]
    field_simp
    linear_combination c * mul_inv_cancel₀ c2
  have h1 : MonotoneOn f (Ico 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico _ _)
      (fun c hc ↦ (hf hc.2).continuousAt.continuousWithinAt) (fun c hc ↦ ?_) fun c hc ↦ ?_
    · rw [interior_Ico] at hc
      exact (hf hc.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at hc
      obtain ⟨c0, c3⟩ := hc
      rw [(hf c3).deriv, sub_nonneg]
      have c1 : 0 < 1 - c := by linarith
      have c2 : 0 < 1 - 2 * c := by linarith
      have h2 := Real.log_le_sub_one_of_pos (div_pos c1 c2)
      rw [Real.log_div c1.ne' c2.ne'] at h2
      refine h2.trans ?_
      rw [div_sub_one c2.ne', div_le_div_iff₀ c2 (mul_pos c1 c2)]
      nlinarith [mul_pos (mul_pos c0 c0) c2]
  have h2 := h1 (left_mem_Ico.mpr (by norm_num)) ⟨h0, hc⟩ h0
  have h3 : f 0 = 0 := by simp [f, area]
  rw [h3] at h2
  exact sub_nonneg.mp h2

lemma area_le {c : ℝ} (h0 : 0 < c) (hc : c ≤ 1 / 2) : area c ≤ 2 * Real.log 2 * c ^ 2 := by
  have hf {c : ℝ} (h0 : 0 < c) (hc : c < 1 / 2) : HasDerivAt (fun c ↦ area c / c ^ 2)
      ((slope c * c ^ 2 - area c * (2 * c)) / (c ^ 2) ^ 2) c :=
    ((hasDerivAt_area hc).div (hasDerivAt_pow 2 c) (by positivity)).congr_deriv (by simp)
  have h1 : MonotoneOn (fun c ↦ area c / c ^ 2) (Ioc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _) (continuous_area.continuousOn.div
      (by fun_prop) fun c hc ↦ (pow_pos hc.1 2).ne') (fun c hc ↦ ?_) fun c hc ↦ ?_
    · rw [interior_Ioc] at hc
      exact (hf hc.1 hc.2).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hc
      rw [(hf hc.1 hc.2).deriv]
      refine div_nonneg ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left (two_mul_area_le hc.1.le hc.2) hc.1.le
      linarith
  have h2 := h1 ⟨h0, hc⟩ (right_mem_Ioc.mpr (by norm_num)) hc
  have h3 : area (1 / 2) = Real.log 2 / 2 := by
    rw [area, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
    norm_num
    ring
  simp only [h3] at h2
  rw [div_le_iff₀ (by positivity)] at h2
  exact h2.trans_eq (by ring)

/-- **The loss.** -/
theorem choose_mul_rpow_le {n m : ℕ} (hm : 2 * m ≤ n) :
    (n.choose m : ℝ) / 2 ^ m * (4 : ℝ) ^ (-((m : ℝ) ^ 2 / n)) ≤
      (∏ i ∈ range m, ((n : ℝ) / 2 - i)) / m.factorial := by
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · simp
  have hn : 0 < n := by omega
  have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hi {i : ℕ} (h : i ∈ range m) : (0 : ℝ) < n - 2 * i := by
    have h1 : 2 * i < n := by have := Finset.mem_range.mp h; omega
    have : (2 * i : ℝ) < n := by exact_mod_cast h1
    linarith
  have hi' {i : ℕ} (h : i ∈ range m) : (0 : ℝ) < n - i := by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith [hi h]
  have e1 : (n.choose m : ℝ) * m.factorial = ∏ i ∈ range m, ((n : ℝ) - i) := by
    have h1 : n.choose m * m.factorial = n.descFactorial m := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    rw [← Nat.cast_mul, h1, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun i h ↦ Nat.cast_sub ?_
    have := Finset.mem_range.mp h
    omega
  have e2 : ∏ i ∈ range m, ((n : ℝ) / 2 - i) = (∏ i ∈ range m, ((n : ℝ) - 2 * i)) / 2 ^ m := by
    rw [← card_range m, ← prod_const, card_range, ← prod_div_distrib]
    exact prod_congr rfl fun i _ ↦ by ring
  have p1 : 0 < ∏ i ∈ range m, ((n : ℝ) - 2 * i) := prod_pos fun i h ↦ hi h
  have p2 : 0 < ∏ i ∈ range m, ((n : ℝ) - i) := prod_pos fun i h ↦ hi' h
  have e3 : Real.log (∏ i ∈ range m, ((n : ℝ) - i)) - Real.log (∏ i ∈ range m, ((n : ℝ) - 2 * i)) =
      ∑ i ∈ range m, slope (i / n) := by
    rw [Real.log_prod fun i h ↦ (hi' h).ne', Real.log_prod fun i h ↦ (hi h).ne',
      ← sum_sub_distrib]
    refine sum_congr rfl fun i h ↦ ?_
    have a1 : (1 : ℝ) - i / n = (n - i) / n := by field_simp
    have a2 : (1 : ℝ) - 2 * (i / n) = (n - 2 * i) / n := by field_simp
    rw [slope, a1, a2, Real.log_div (hi' h).ne' n0.ne', Real.log_div (hi h).ne' n0.ne']
    ring
  have h1 := sum_slope_le hn hm
  have h2 : area (m / n) ≤ 2 * Real.log 2 * ((m : ℝ) / n) ^ 2 := by
    refine area_le (div_pos (Nat.cast_pos.mpr m0) n0) ?_
    rw [div_le_div_iff₀ n0 (by norm_num)]
    have : (2 * m : ℝ) ≤ n := by exact_mod_cast hm
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 n0.le
  have h4 : (n : ℝ) * (2 * Real.log 2 * ((m : ℝ) / n) ^ 2) = Real.log 4 * ((m : ℝ) ^ 2 / n) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    field_simp
    norm_num
  have h5 : (∏ i ∈ range m, ((n : ℝ) - i)) * (4 : ℝ) ^ (-((m : ℝ) ^ 2 / n)) ≤
      ∏ i ∈ range m, ((n : ℝ) - 2 * i) := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_log p2, ← Real.exp_add,
      ← Real.le_log_iff_exp_le p1]
    linarith
  have f0 : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  rw [e2, le_div_iff₀ f0, le_div_iff₀ (by positivity)]
  calc _ = (n.choose m : ℝ) * m.factorial * (4 : ℝ) ^ (-((m : ℝ) ^ 2 / n)) := by field_simp
    _ ≤ _ := by rw [e1]; exact h5

end ClearSets.Loss
