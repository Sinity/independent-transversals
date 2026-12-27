import Activity.Signs
import Activity.Abel
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# All prefixes of the uncapped sign sum, up to the threshold

`NTSign.fac r j * NTSign.bracket r j = x^j/j! * (r^j - (1+r)(-1)^j)` with `x = r/(1+2r)`.
The only hypothesis is the scalar one, `r(1+r)/(1+2r) ≤ log (1+r)`.
-/

open Finset NTSign
namespace Neutral

/-- The largest factor gained by deleting a row. -/
noncomputable def rate (r : ℝ) : ℝ := r * (1 + r) / (1 + 2*r)

theorem rate_pos {r : ℝ} (hr : 0 < r) : 0 < rate r := by unfold rate; positivity

theorem fac_pos {r : ℝ} (hr : 0 < r) (j : ℕ) : 0 < fac r j := by
  have := x_pos hr
  unfold fac; positivity

theorem fac_succ (r : ℝ) (j : ℕ) : fac r (j+1) = x r / ((j:ℝ)+1) * fac r j := by
  have : ((j:ℝ)+1) ≠ 0 := by positivity
  have h : (j.factorial : ℝ) ≠ 0 := by positivity
  unfold fac
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

private lemma neg_one_pow_bounds (j : ℕ) : -1 ≤ (-1:ℝ)^j ∧ (-1:ℝ)^j ≤ 1 := by
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> norm_num

/-- The middle range for any weights contracting like `x^j/j!`, by a geometric bound on the terms
from three onward. It covers both the factorial and the binomial weights. -/
theorem prefix_middle_of {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 5/4) {b : ℕ → ℝ} (hb0 : ∀ j, 0 ≤ b j)
    (hb2 : 0 < b 2) (hstep : ∀ j : ℕ, 2 ≤ j → ((j:ℝ)+1) * b (j+1) ≤ x r * b j)
    {k : ℕ} (hk : 2 ≤ k) : ∑ j ∈ Icc 2 k, b j * bracket r j < 0 := by
  have hr : 0 < r := by linarith
  have hx := x_pos hr
  have hx' : x r ≤ 5/14 := by
    unfold x
    rw [div_le_iff₀ (by linarith)]
    linarith
  let U : ℕ → ℝ := fun j => b j * (r^j + (1+r))
  have hU (j : ℕ) : 0 ≤ U j := mul_nonneg (hb0 j) (by positivity)
  have hb (j : ℕ) : b j * bracket r j ≤ U j := by
    refine mul_le_mul_of_nonneg_left ?_ (hb0 j)
    unfold bracket
    nlinarith [(neg_one_pow_bounds j).1]
  have hs (j : ℕ) (hj : 3 ≤ j) : U (j+1) ≤ 25/224 * U j := by
    have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
    have hq : b (j+1) ≤ 5/56 * b j := by
      have := hstep j (by omega)
      nlinarith [hb0 (j+1), hb0 j, mul_le_mul_of_nonneg_right hx' (hb0 j)]
    have hp : r^(j+1) + (1+r) ≤ 5/4 * (r^j + (1+r)) := by
      have : 0 < r^j := by positivity
      rw [pow_succ]; nlinarith
    calc U (j+1) ≤ 5/56 * b j * (5/4 * (r^j + (1+r))) :=
          mul_le_mul hq hp (by positivity) (mul_nonneg (by norm_num) (hb0 j))
      _ = _ := by simp only [U]; ring
  have key : ∀ k, 2 ≤ k → (∑ j ∈ Icc 2 k, b j * bracket r j) + 224/199 * U (k+1)
      ≤ b 2 * bracket r 2 + 224/199 * U 3 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Icc_succ_top (by omega)]
      have := hs (k+1) (by omega)
      have := hb (k+1)
      linarith
  refine lt_of_le_of_lt (le_trans (le_add_of_nonneg_right ?_) (key k hk)) ?_
  · exact mul_nonneg (by norm_num) (hU _)
  · have e3 : b 3 ≤ x r / 3 * b 2 := by
      have := hstep 2 le_rfl
      norm_num at this
      linarith
    have h3 : r^3 ≤ (5/4)^3 := pow_le_pow_left₀ hr.le h2 3
    have h4 : U 3 ≤ x r / 3 * b 2 * (r^3 + (1+r)) :=
      mul_le_mul_of_nonneg_right e3 (by positivity)
    have h5 : x r * (r^3 + (1+r)) ≤ 5/14 * ((5/4)^3 + (1+5/4)) := by gcongr
    have h6 : b 2 * bracket r 2 + 224/199 * (x r / 3 * b 2 * (r^3 + (1+r)))
        = b 2 * (r^2 - (1+r) + 224/597 * (x r * (r^3 + (1+r)))) := by
      simp only [bracket]; ring
    have h7 : r^2 - (1+r) + 224/597 * (x r * (r^3 + (1+r))) < 0 := by nlinarith
    linarith [mul_neg_of_pos_of_neg hb2 h7]

theorem prefix_middle {r : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ 5/4) {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Icc 2 k, fac r j * bracket r j < 0 := by
  have hr : 0 < r := by linarith
  refine prefix_middle_of h1 h2 (fun j => (fac_pos hr j).le) (fac_pos hr 2) (fun j _ => ?_) hk
  have : ((j:ℝ)+1) ≠ 0 := by positivity
  rw [fac_succ, ← mul_assoc, mul_div_cancel₀ _ this]

/-- Constant and linear terms cancel. -/
theorem head_zero {r : ℝ} (hr : 0 < r) :
    ∑ j ∈ range 2, fac r j * bracket r j = 0 := by
  have : (1 + 2*r) ≠ 0 := by positivity
  simp only [sum_range_succ, sum_range_zero, fac, bracket, x]
  norm_num
  field_simp
  ring

theorem hasSum_all (r : ℝ) : HasSum (fun j => fac r j * bracket r j)
    (Real.exp (x r * r) - (1+r) * Real.exp (-x r)) := by
  have h (y : ℝ) : HasSum (fun n : ℕ => y^n / (n.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  convert (h (x r * r)).sub ((h (-x r)).mul_left (1+r)) using 1
  funext j
  unfold fac bracket
  rw [mul_pow, neg_pow (x r)]
  ring

/-- The complete exponential sum has the right sign exactly under the scalar condition. -/
theorem total_nonpos_iff {r : ℝ} (hr : 0 < r) :
    Real.exp (x r * r) - (1+r) * Real.exp (-x r) ≤ 0 ↔ rate r ≤ Real.log (1+r) := by
  have e : rate r = x r * r + x r := by unfold rate x; ring
  rw [Real.le_log_iff_exp_le (by linarith), e, Real.exp_add, sub_nonpos, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]

theorem bracket_pos {r : ℝ} (hr : 5/4 ≤ r) {j : ℕ} (hj : 3 ≤ j) : 0 < bracket r j := by
  have h0 : 0 < r := by linarith
  unfold bracket
  rcases Nat.lt_or_ge j 4 with h | h
  · obtain rfl : j = 3 := by omega
    have : 0 < r^3 := by positivity
    norm_num
    linarith
  · have h4 : r^4 ≤ r^j := pow_le_pow_right₀ (by linarith) h
    have h3 : (5/4)^3 ≤ r^3 := pow_le_pow_left₀ (by norm_num) hr 3
    have : 1 + r < r^4 := by nlinarith
    nlinarith [(neg_one_pow_bounds j).2]

/-- Every prefix is strictly negative, up to and including the uncapped threshold. -/
theorem prefix_neg {r : ℝ} (hr : 0 < r) (hL : rate r ≤ Real.log (1+r)) {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Icc 2 k, fac r j * bracket r j < 0 := by
  rcases le_total r 1 with h | h
  · exact strict hr h hk (fac_factors hr k)
  rcases le_total r (5/4) with h' | h'
  · exact prefix_middle h h' hk
  have e (n : ℕ) (hn : 2 ≤ n) : ∑ j ∈ range (n+1), fac r j * bracket r j =
      ∑ j ∈ Icc 2 n, fac r j * bracket r j := by
    rw [← sum_range_add_sum_Ico _ (show 2 ≤ n+1 by omega), head_zero hr, zero_add,
      Ico_add_one_right_eq_Icc]
  have hs := sum_le_hasSum (range (k+2)) (fun j hj => mul_nonneg (fac_pos hr j).le
    (bracket_pos h' (by rw [mem_range] at hj; omega)).le) (hasSum_all r)
  rw [sum_range_succ, e k hk] at hs
  have := mul_pos (fac_pos hr (k+1)) (bracket_pos h' (show 3 ≤ k+1 by omega))
  linarith [(total_nonpos_iff hr).mpr hL]

/-- Conversely the prefixes detect the threshold: nonpositivity of all of them forces it. -/
theorem prefix_iff {r : ℝ} (hr : 0 < r) :
    (∀ k, 2 ≤ k → ∑ j ∈ Icc 2 k, fac r j * bracket r j ≤ 0) ↔ rate r ≤ Real.log (1+r) := by
  refine ⟨fun h => ?_, fun h k hk => (prefix_neg hr h hk).le⟩
  rw [← total_nonpos_iff hr]
  refine le_of_tendsto (hasSum_all r).tendsto_sum_nat ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  rw [← sum_range_add_sum_Ico _ (show 2 ≤ m+1 by omega), head_zero hr, zero_add,
    Ico_add_one_right_eq_Icc]
  exact h m (by omega)

end Neutral
