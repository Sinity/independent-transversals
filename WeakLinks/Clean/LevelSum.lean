module

public import WeakLinks.Clean.Basic
import WeakLinks.Clean.Pick
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The average of the logarithms of the levels

The levels decrease in equal steps from `1` to `(1 - 6 * η) / 2`. The sum of their logarithms is
compared with a telescoping sum of values of `x * log x - x`, whose derivative is `log x`.
-/

public section

namespace WeakLinks.Sample

open Finset Real

/-- The tangent of the convex function `x * log x - x` at `x`. -/
theorem mul_log_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x * log x - x) - (y * log y - y) ≤ (x - y) * log x := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hy.le
  rw [log_div hx.ne' hy.ne', mul_sub y (x / y), mul_div_cancel₀ _ hy.ne'] at h
  linarith

/-- The average over the colours of the logarithm of the level. -/
theorem le_sum_log_level {η : ℝ} {K : ℕ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 18) (hK : 0 < K) :
    -(1 - log 2) - 6 * η ≤ (∑ j ∈ range K, log (level η K j)) / K := by
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have pos : ∀ j ≤ K, 0 < level η K j := fun j hj ↦ by
    linarith [one_third_le_level hη hη' hj]
  have step : ∀ j ∈ range K, (level η K j * log (level η K j) - level η K j) -
      (level η K (j + 1) * log (level η K (j + 1)) - level η K (j + 1)) ≤
        (1 + 6 * η) / (2 * K) * log (level η K j) := fun j hj ↦ by
    have hj := mem_range.mp hj
    refine (mul_log_sub_le (pos j hj.le) (pos (j + 1) hj)).trans_eq (congrArg (· * _) ?_)
    unfold level
    push_cast
    ring
  have h := sum_le_sum step
  have h0 : level η K 0 = 1 := by simp [level]
  have h1 : level η K K = (1 - 6 * η) / 2 := by
    unfold level
    field_simp
    ring
  rw [sum_range_sub' fun j ↦ level η K j * log (level η K j) - level η K j, ← mul_sum, h0, h1,
    log_one, log_div (by linarith) two_ne_zero] at h
  have h2 : log (1 - 6 * η) ≤ -(6 * η) := by
    linarith [log_le_sub_one_of_pos (show 0 < 1 - 6 * η by linarith)]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 - 6 * η) / 2 by linarith)
  have h4 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have h5 := mul_nonneg hη (sub_nonneg.mpr h4)
  have h6 : (1 + 6 * η) / (2 * K) * ∑ j ∈ range K, log (level η K j) =
      (1 + 6 * η) / 2 * ((∑ j ∈ range K, log (level η K j)) / K) := by field_simp
  rw [h6] at h
  refine le_of_mul_le_mul_left (le_trans ?_ h) (show 0 < (1 + 6 * η) / 2 by linarith)
  nlinarith

end WeakLinks.Sample
