import Helpers.Fail
import ConstantNine.Schedule

/-!
# The deadlines

At deadline `j` at most the share `0.09 / 1.01 ^ j` of the rows may be late.
-/

namespace Helpers

open Finset Function Real
open Palette (Law)
open ConstantNine (log_le_pow)

noncomputable section

def share (j : ℕ) : ℝ := 0.09 / 1.01 ^ j

def tail (j : ℕ) : ℝ := 100 * share j

def dead (j : ℕ) : ℝ := 2.477 / share j + 9.06 + j / 40

def later (j : ℕ) : ℝ := 2.477 * 1.01 / share j + 10201 / 8040

/-- The probability of a level of at least `l`. -/
def surv (d l : ℕ) : ℝ := if l = 0 then 1 else exp (-(dead (l - 1) / d))

theorem share_pos (j : ℕ) : 0 < share j := by unfold share; positivity

theorem share_inv (j : ℕ) : 1 / share j = 1.01 ^ j / 0.09 := by unfold share; field_simp

theorem share_le (j : ℕ) : share j ≤ 0.09 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem share_tail (j : ℕ) : share (j + 1) + tail (j + 1) ≤ tail j := by
  have e : share (j + 1) = 100 / 101 * share j := by
    unfold share; rw [pow_succ]; field_simp; norm_num
  unfold tail
  rw [e]
  linarith

theorem tail_nonneg (j : ℕ) : 0 ≤ tail j := by
  have := share_pos j
  unfold tail
  positivity

theorem dead_eq (j : ℕ) : dead j = 2.477 / 0.09 * 1.01 ^ j + 9.06 + j / 40 := by
  have := share_inv j
  rw [dead, div_eq_mul_one_div, this]
  ring

theorem later_eq (j : ℕ) : later j = 2.477 * 1.01 / 0.09 * 1.01 ^ j + 10201 / 8040 := by
  have := share_inv j
  rw [later, div_eq_mul_one_div, this]
  ring

theorem dead_pos (j : ℕ) : 0 < dead j := by rw [dead_eq]; positivity

theorem later_pos (j : ℕ) : 0 < later j := by rw [later_eq]; positivity

theorem dead_mono (j : ℕ) : dead j ≤ dead (j + 1) := by
  rw [dead_eq, dead_eq, pow_succ]
  have : (0 : ℝ) < 1.01 ^ j := by positivity
  push_cast
  linarith

theorem later_tail (j : ℕ) :
    dead (j + 1) - dead j + (1.0201 : ℝ)⁻¹ * later (j + 1) ≤ later j := by
  rw [dead_eq, dead_eq, later_eq, later_eq, pow_succ]
  push_cast
  refine le_of_eq ?_
  ring

theorem surv_succ (d l : ℕ) : surv d (l + 1) = exp (-(dead l / d)) := by simp [surv]

theorem surv_law {d : ℕ} (hd : 1 ≤ d) :
    Law (surv d) (fun l ↦ (dead (l + 1) - dead l) / d) (fun j ↦ later j / d) (1.0201 : ℝ)⁻¹ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨by simp [surv], fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, by norm_num⟩
  · unfold surv
    split_ifs
    · norm_num
    · exact exp_pos _
  · cases l with
    | zero =>
      rw [surv_succ, surv, if_pos rfl, exp_le_one_iff]
      have := dead_pos 0
      have : 0 ≤ dead 0 / d := by positivity
      linarith
    | succ l =>
      rw [surv_succ, surv_succ, exp_le_exp, neg_le_neg_iff]
      gcongr
      exact dead_mono l
  · rw [surv_succ, show l + 2 = l + 1 + 1 by ring, surv_succ]
    have e : exp (-(dead (l + 1) / d)) =
        exp (-(dead l / d)) * exp (-((dead (l + 1) - dead l) / d)) := by
      rw [← exp_add]; congr 1; ring
    rw [e]
    have h1 := add_one_le_exp (-((dead (l + 1) - dead l) / d))
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (-(dead l / d))).le
    linarith
  · have := later_pos j
    positivity
  · have h1 := div_le_div_of_nonneg_right (later_tail j) hd0.le
    refine le_trans (le_of_eq ?_) h1
    ring

theorem log_ratio (j : ℕ) : log (2 * later j / (25 / 4 * share j)) ≤ 4.64 + 0.02 * j := by
  have hp : (1 : ℝ) ≤ 1.01 ^ j := one_le_pow₀ (by norm_num)
  have e : 2 * later j / (25 / 4 * share j) = 8 / 25 * later j * (1.01 ^ j / 0.09) := by
    rw [← share_inv]; field_simp; ring
  have h1 : 2 * later j / (25 / 4 * share j) ≤ 103.35 * (1.01 ^ j * 1.01 ^ j) := by
    rw [e, later_eq]
    have : (0 : ℝ) ≤ 1.01 ^ j * (1.01 ^ j - 1) := mul_nonneg (by linarith) (by linarith)
    have hq : (0 : ℝ) ≤ 1.01 ^ j := by linarith
    norm_num at this hq ⊢
    nlinarith
  have h2 := log_le_log (by have := later_pos j; have := share_pos j; positivity) h1
  rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity), log_pow] at h2
  have h3 := log_le_pow (by norm_num : (0 : ℝ) < 103.35) 13 87 (by norm_num)
  have h4 : log 1.01 ≤ 0.01 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.01)
    norm_num at this ⊢
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) j)
  norm_num at h2 h3 h5 ⊢
  linarith

theorem log_small (j : ℕ) : log (2 * later j / (25 / 4 * share j)) ≤ 4 / 5 * dead j := by
  refine (log_ratio j).trans ?_
  rw [dead_eq]
  have hp : (0 : ℝ) < 1.01 ^ j := by positivity
  linarith

/-- The acceleration of the clocks at a deadline. -/
def boost (j : ℕ) : ℝ := 2 / 5 * share j

theorem boost_nonneg (j : ℕ) : 0 ≤ boost j := by
  have := share_pos j
  unfold boost
  positivity

theorem log_boost (j : ℕ) :
    log (2 * later j / (25 / 4 * share j)) ≤ 4 / 5 * ((1 + boost j) * dead j) := by
  refine (log_small j).trans ?_
  have := mul_nonneg (boost_nonneg j) (dead_pos j).le
  linarith

theorem share_mul_le (j : ℕ) : share j * j ≤ 9 := by
  have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 0.01) j
  norm_num at h1
  unfold share
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  norm_num
  linarith

/-- At every deadline the exponent is negative. -/
theorem rateOf_le (j : ℕ) :
    rateOf (share j) (tail j) ((1 + boost j) * dead j) (later j) 1.0201 +
      (dead j * boost j ^ 2 + 1 / 8000 * (boost j + boost j * dead j)) ≤ -(1 / 4000) := by
  have h0 := share_pos j
  have h1 := mul_le_mul_of_nonneg_left (log_ratio j) h0.le
  have h2 : log 1.0201 ≤ 0.02 := by
    have e : (1.0201 : ℝ) = 1.01 ^ 2 := by norm_num
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.01)
    rw [e, log_pow]
    norm_num at this ⊢
    linarith
  have h3 := log_le_pow (by norm_num : (0 : ℝ) < 29 / 4) 7 20 (by norm_num)
  have h4 : share j * dead j = 2.477 + 9.06 * share j + share j * j / 40 := by
    unfold dead; field_simp
  have h5 := mul_le_mul_of_nonneg_left h2 (tail_nonneg j)
  have hj : (0 : ℝ) ≤ share j * j := by positivity
  have hs := share_le j
  have hl := share_mul_le j
  obtain ⟨x, hx⟩ : ∃ x, x = share j := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = share j * dead j := ⟨_, rfl⟩
  -- the gain of the tilt
  have e1 : dead j * boost j ^ 2 = 4 / 25 * (x * y) := by rw [hx, hy, boost]; ring
  have e2 : boost j + boost j * dead j = 2 / 5 * x + 2 / 5 * y := by rw [hx, hy, boost]; ring
  have e : share j * (log (2 * later j / (25 / 4 * share j)) - 4 / 5 * ((1 + boost j) * dead j)) =
      share j * log (2 * later j / (25 / 4 * share j)) - 4 / 5 * y - 8 / 25 * (x * y) := by
    rw [hx, hy, boost]; ring
  have y0 : 2.477 + 9.06 * x ≤ y := by rw [hy, h4, hx]; linarith
  have y1 : y ≤ 4 := by rw [hy, h4]; norm_num at hs ⊢; linarith
  have gain := mul_le_mul_of_nonneg_left y0 (hx ▸ h0.le : 0 ≤ x)
  unfold rateOf
  rw [e, e1, e2]
  unfold tail at h5 ⊢
  rw [← hy] at h4
  rw [← hx] at h0 h1 h4 h5 hj hs hl ⊢
  norm_num at h1 h3 h4 h5 hs gain ⊢
  nlinarith [mul_nonneg h0.le h0.le]

end

end Helpers
