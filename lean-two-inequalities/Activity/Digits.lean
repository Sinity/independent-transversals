import Activity.Sharp

/-!
# Rational bounds for the uncapped threshold
-/

open Finset
open scoped Classical
namespace Neutral

theorem par_eq {r : ℝ} (hr : 0 < r) : par (r*(1+r)) = r := by
  have h : 1 + 4*(r*(1+r)) = (1+2*r)^2 := by ring
  rw [par, h, Real.sqrt_sq (by linarith)]
  ring

theorem below_param {r : ℝ} (hr : 0 < r) : Below (r*(1+r)) ↔ rate r ≤ Real.log (1+r) := by
  rw [below_iff (by positivity), par_eq hr]

theorem below_lower : Below ((1322325/1000000 : ℝ) * (1 + 1322325/1000000)) := by
  rw [below_param (by norm_num), Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound' (x := rate (1322325/1000000))
    (rate_pos (by norm_num)).le (by unfold rate; norm_num) (n := 13) (by norm_num)
  refine h.trans ?_
  unfold rate
  norm_num [sum_range_succ, Nat.factorial]

theorem not_below_upper : ¬ Below ((1322326/1000000 : ℝ) * (1 + 1322326/1000000)) := by
  rw [below_param (by norm_num), not_le, Real.log_lt_iff_lt_exp (by norm_num)]
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (rate_pos (by norm_num)).le 13)
  unfold rate
  norm_num [sum_range_succ, Nat.factorial]

/-- **Main theorem in one statement.** There is a number `τ` between `3.070868` and `3.070873` such
that the infinite-ring occupancy is a lower bound for every row of every finite full system exactly
when the activity is at most `τ`. -/
theorem uncapped_threshold : ∃ τ : ℝ, 3.070868 < τ ∧ τ < 3.070873 ∧ ∀ t, 0 < t →
    ((∀ (R : Type) (L : R → Type) [Fintype R] [∀ r, Fintype (L r)] (G : SimpleGraph (Σ r, L r))
      (m : (Σ r, L r) → ℝ), IsSystem G m → ∀ i, 1 - 1/√(1+4*t) ≤ occupancy G m t i) ↔ t ≤ τ) := by
  obtain ⟨τ, -, h⟩ := exists_threshold
  refine ⟨τ, ?_, ?_, fun t ht => (occupancy_iff ht).trans (h t ht)⟩
  · exact lt_of_lt_of_le (by norm_num) ((h _ (by norm_num)).mp below_lower)
  · have := mt (h _ (by norm_num)).mpr not_below_upper
    exact (not_le.mp this).trans (by norm_num)

end Neutral
