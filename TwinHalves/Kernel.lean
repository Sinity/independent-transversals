module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inequality behind the deletion of a row

Let `ν` be a law on a finite set, `l` a function on it, `a` a real number and `c` a counting
function. A point `m` is free if `c m = 0`. `exp_mul_pow_le` bounds an exponential of the mean of
`(l - a)⁺ (1 - c)`, times a power of the mean of `exp (-(a - l)⁺)` over the free points, by the mean
of `exp l` over the free points, plus `exp a` if the power is the zeroth one. The proof uses only
that the exponential function lies above its tangents.
-/

public section

namespace TwinHalves

open Finset

/-- The exponential function lies above its tangents. -/
theorem exp_mul_le_exp (s q : ℝ) : Real.exp s * (1 + q - s) ≤ Real.exp q := by
  have h : Real.exp q = Real.exp s * Real.exp (q - s) := by rw [← Real.exp_add]; congr 1; ring
  rw [h]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (q - s)]) (Real.exp_pos s).le

variable {V : Type*} [Fintype V] {ν : V → ℝ}

/-- The inequality of the means, for the exponential function. -/
theorem exp_sum_le (h0 : ∀ m, 0 ≤ ν m) (h1 : ∑ m, ν m = 1) (l : V → ℝ) :
    Real.exp (∑ m, ν m * l m) ≤ ∑ m, ν m * Real.exp (l m) := by
  set s := ∑ m, ν m * l m with hs
  calc Real.exp s = ∑ m, ν m * (Real.exp s * (1 + l m - s)) := by
        have : ∀ m, ν m * (Real.exp s * (1 + l m - s))
            = Real.exp s * (1 - s) * ν m + Real.exp s * (ν m * l m) := fun m ↦ by ring
        simp only [this, sum_add_distrib, ← mul_sum, h1, ← hs]
        ring
    _ ≤ _ := sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (exp_mul_le_exp _ _) (h0 m)

theorem exp_mul_pow_le (h0 : ∀ m, 0 ≤ ν m) (h1 : ∑ m, ν m = 1) (l : V → ℝ) (a : ℝ) (c : V → ℕ)
    (k : ℕ) :
    Real.exp (a + ∑ m, ν m * max (l m - a) 0 * (1 - c m)) *
        (∑ m, ν m * (Real.exp (-max (a - l m) 0) * if c m = 0 then 1 else 0)) ^ k
      ≤ (if k = 0 then Real.exp a else 0) +
        ∑ m, ν m * (Real.exp (l m) * if c m = 0 then 1 else 0) := by
  set χ : V → ℝ := fun m ↦ if c m = 0 then 1 else 0 with hχ
  have hχ0 : ∀ m, 0 ≤ χ m := fun m ↦ by simp only [hχ]; split_ifs <;> norm_num
  have hχ1 : ∀ m, χ m ≤ 1 := fun m ↦ by simp only [hχ]; split_ifs <;> norm_num
  set s := ∑ m, ν m * (max (l m - a) 0 * χ m) with hs
  have hs0 : 0 ≤ s := sum_nonneg fun m _ ↦
    mul_nonneg (h0 m) (mul_nonneg (le_max_right _ _) (hχ0 m))
  set φ := ∑ m, ν m * (Real.exp (-max (a - l m) 0) * χ m) with hφ
  have hφ0 : 0 ≤ φ := sum_nonneg fun m _ ↦
    mul_nonneg (h0 m) (mul_nonneg (Real.exp_pos _).le (hχ0 m))
  have hφ1 : φ ≤ 1 := by
    rw [← h1]
    refine sum_le_sum fun m _ ↦ mul_le_of_le_one_right (h0 m)
      ((mul_le_of_le_one_left (hχ0 m) (Real.exp_le_one_iff.mpr ?_)).trans (hχ1 m))
    linarith [le_max_right (a - l m) 0]
  -- only the free points matter in the exponent
  have hexp : Real.exp (a + ∑ m, ν m * max (l m - a) 0 * (1 - c m)) ≤ Real.exp a * Real.exp s := by
    rw [← Real.exp_add, Real.exp_le_exp]
    refine add_le_add_right (sum_le_sum fun m _ ↦ ?_) a
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)) (h0 m)
    simp only [hχ]
    split_ifs with hc
    · simp [hc]
    · have : (1 : ℝ) ≤ c m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
      linarith
  refine (mul_le_mul_of_nonneg_right hexp (pow_nonneg hφ0 k)).trans ?_
  have hsplit : ∀ m, Real.exp a * (Real.exp (-max (a - l m) 0) * Real.exp (max (l m - a) 0))
      = Real.exp (l m) := by
    intro m
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rcases le_total (l m) a with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hprod : ∀ m, max (l m - a) 0 * Real.exp (-max (a - l m) 0) = max (l m - a) 0 := by
    intro m
    rcases le_total (l m) a with h | h
    · rw [max_eq_right (by linarith), zero_mul]
    · rw [max_eq_right (a := a - l m) (by linarith), neg_zero, Real.exp_zero, mul_one]
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [pow_zero, mul_one, ite_eq_left rfl]
    have h2 : Real.exp s ≤ ∑ m, ν m * Real.exp (max (l m - a) 0 * χ m) := exp_sum_le h0 h1 _
    calc Real.exp a * Real.exp s
        ≤ Real.exp a * ∑ m, ν m * (1 + Real.exp (-max (a - l m) 0) *
            Real.exp (max (l m - a) 0) * χ m) := by
          refine mul_le_mul_of_nonneg_left (h2.trans (sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left ?_ (h0 m))) (Real.exp_pos a).le
          simp only [hχ]
          split_ifs with hc
          · rw [mul_one, mul_one]
            rcases le_total (l m) a with h | h
            · rw [max_eq_right (a := l m - a) (by linarith), Real.exp_zero]
              linarith [Real.exp_pos (-max (a - l m) 0)]
            · rw [max_eq_right (a := a - l m) (by linarith), neg_zero, Real.exp_zero]
              linarith
          · simp
      _ = _ := by
          rw [mul_sum]
          have : ∀ m, Real.exp a * (ν m * (1 + Real.exp (-max (a - l m) 0) *
              Real.exp (max (l m - a) 0) * χ m))
              = Real.exp a * ν m + ν m * (Real.exp (l m) * χ m) := by
            intro m; rw [← hsplit m]; ring
          simp only [this, sum_add_distrib, ← mul_sum, h1, mul_one]
          rfl
  · rw [ite_eq_right hk.ne', zero_add]
    have hpow : φ ^ k ≤ φ := pow_le_of_le_one hφ0 hφ1 hk.ne'
    have h2 : Real.exp s * φ ≤ ∑ m, ν m * (Real.exp (-max (a - l m) 0) * χ m) *
        (Real.exp s * (1 + max (l m - a) 0 - s)) := by
      have : ∀ m, ν m * (Real.exp (-max (a - l m) 0) * χ m) *
          (Real.exp s * (1 + max (l m - a) 0 - s))
          = Real.exp s * (1 - s) * (ν m * (Real.exp (-max (a - l m) 0) * χ m))
            + Real.exp s * (ν m * (max (l m - a) 0 * χ m)) := by
        intro m
        calc _ = Real.exp s * (1 - s) * (ν m * (Real.exp (-max (a - l m) 0) * χ m))
              + Real.exp s * (ν m * (max (l m - a) 0 * Real.exp (-max (a - l m) 0) * χ m)) := by
              ring
          _ = _ := by rw [hprod]
      simp only [this, sum_add_distrib, ← mul_sum, ← hs, ← hφ]
      nlinarith [mul_nonneg (Real.exp_pos s).le (mul_nonneg hs0 (sub_nonneg.mpr hφ1))]
    calc Real.exp a * Real.exp s * φ ^ k ≤ Real.exp a * (Real.exp s * φ) := by
          rw [mul_assoc]; gcongr
      _ ≤ Real.exp a * ∑ m, ν m * (Real.exp (-max (a - l m) 0) * χ m) *
            Real.exp (max (l m - a) 0) := by
          refine mul_le_mul_of_nonneg_left (h2.trans (sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (exp_mul_le_exp _ _) ?_)) (Real.exp_pos a).le
          exact mul_nonneg (h0 m) (mul_nonneg (Real.exp_pos _).le (hχ0 m))
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [← hsplit m]; ring

end TwinHalves
