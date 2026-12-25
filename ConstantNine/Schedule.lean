module

public import ConstantTen.Schedule
public import ConstantNine.Stage

@[expose] public section

/-!
# The stages

As in `ConstantTen.Schedule`, stage `j` leaves at most the share `share j = 1 / (12 * 3 ^ j)` of
the rows without a mark, and the stages take place in the order `J - 1, …, 1, 0`. The rates are
smaller.
-/

namespace ConstantNine

open Finset Real
open ConstantTen (share share_pos log_le log_three_le)

noncomputable section

/-- Half of `rate j * share j`. -/
def level (j : ℕ) : ℝ :=
  if j = 0 then 7.175 else if j = 1 then 8.852 else 7.61 + 1.37 * j

def rate (j : ℕ) : ℝ := 24 * 3 ^ j * level j

/-- The rate for the comparison. -/
def rate' (j : ℕ) : ℝ := 2 * (1 - share j) / share j

theorem share_le (j : ℕ) : share j ≤ 1 / 12 := by
  unfold share
  have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := j)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem level_ge (j : ℕ) : 7 ≤ level j := by
  unfold level
  split_ifs
  · norm_num
  · norm_num
  · linarith [Nat.cast_nonneg (α := ℝ) j]

theorem rate_eq (j : ℕ) : rate j = 2 * level j / share j := by
  unfold rate share; field_simp; ring

theorem rate_pos (j : ℕ) : 0 < rate j := by
  have := level_ge j
  unfold rate
  positivity

theorem rate'_pos (j : ℕ) : 0 < rate' j := by
  have := share_pos j
  have := share_le j
  exact div_pos (by linarith) (by linarith)

theorem gap_eq (j : ℕ) : (rate j - rate' j) / 2 = (level j - 1) / share j + 1 := by
  have := share_pos j
  rw [rate_eq, rate']
  field_simp
  ring

theorem gap_ge (j : ℕ) : 6 / share j ≤ (rate j - rate' j) / 2 := by
  have := share_pos j
  rw [gap_eq]
  have h : 6 / share j ≤ (level j - 1) / share j := by
    gcongr
    linarith [level_ge j]
  linarith

theorem gap_ge' (j : ℕ) : 17 ≤ (rate j - rate' j) / 2 := by
  refine le_trans ?_ (gap_ge j)
  rw [le_div_iff₀ (share_pos j)]
  linarith [share_le j]

theorem cost_eq (j : ℕ) : cost (rate j) (rate' j) =
    2 * log (level j) - log (share j) - log (1 - share j) + 1 / 100000 := by
  have h0 := share_pos j
  have h1 : 0 < 1 - share j := by linarith [share_le j]
  have h2 := level_ge j
  have e : rate j ^ 2 / (2 * rate' j) = level j ^ 2 / (share j * (1 - share j)) := by
    rw [rate_eq, rate']
    field_simp
  rw [cost, e, log_div (by positivity) (by positivity), log_pow, log_mul h0.ne' h1.ne']
  push_cast
  ring

theorem cost_nonneg (j : ℕ) : 0 ≤ cost (rate j) (rate' j) := by
  have h0 := share_pos j
  have h1 := share_le j
  rw [cost_eq]
  have := log_nonneg (by linarith [level_ge j] : 1 ≤ level j)
  have := log_nonpos h0.le (by linarith)
  have := log_nonpos (by linarith : 0 ≤ 1 - share j) (by linarith)
  linarith

theorem theta_nonneg (j : ℕ) : 0 ≤ cost (rate j) (rate' j) + (rate j - rate' j) / 2 +
    log (share j) - log (1 - share j) := by
  have h0 := share_pos j
  have h1 := share_le j
  rw [cost_eq]
  have := log_nonneg (by linarith [level_ge j] : 1 ≤ level j)
  have := log_nonpos (by linarith : 0 ≤ 1 - share j) (by linarith)
  linarith [gap_ge' j]

theorem exponent_eq (j : ℕ) : exponent (share j) (rate j) (rate' j) =
    2 * (1 - share j) * log (level j / (1 - share j)) - log (share j) +
      (1 - share j) * (1 + 1 / 100000) - level j := by
  have h0 := share_pos j
  have h1 : 0 < 1 - share j := by linarith [share_le j]
  have h2 := level_ge j
  have e : share j * ((level j - 1) / share j + 1) = level j - 1 + share j := by field_simp
  rw [exponent, cost_eq, gap_eq, log_div (by positivity) h1.ne']
  linear_combination -e

/-- An upper bound for a logarithm from a power near a power of two. -/
theorem log_le_pow {x : ℝ} (hx : 0 < x) (N m : ℕ) (hN : 0 < N) :
    log x ≤ (m * 0.6931471808 + (x ^ N / 2 ^ m - 1)) / N := by
  have h := log_le (pow_pos hx N) m
  rw [log_pow] at h
  rw [le_div_iff₀ (by exact_mod_cast hN)]
  linarith

theorem log_share (j : ℕ) : log (share j) = -log (12 * 3 ^ j) := by
  rw [share, one_div, log_inv]

/-- From the fourth stage on a simpler bound is enough. -/
theorem late (j : ℕ) : 2 * log (level (j + 3)) + 1 + 1 / 100000 - level (j + 3) +
    log (12 * 3 ^ (j + 3)) ≤ -((j + 3 + 1 : ℕ) : ℝ) / 2500 := by
  have e0 (j : ℕ) : level (j + 3) = 11.72 + 1.37 * j := by
    simp only [level, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false,
      show j + 3 ≠ 1 by omega]
    push_cast
    ring
  induction j with
  | zero =>
    have h1 := log_le_pow (by norm_num : (0 : ℝ) < 11.72) 9 32 (by norm_num)
    have h2 := log_le_pow (by norm_num : (0 : ℝ) < 324) 3 25 (by norm_num)
    rw [e0]
    norm_num at h1 h2 ⊢
    linarith
  | succ j ih =>
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : level (j + 1 + 3) = level (j + 3) * (1 + 1.37 / level (j + 3)) := by
      have : 0 < level (j + 3) := by linarith [level_ge (j + 3)]
      rw [mul_add, mul_one, mul_div_cancel₀ _ this.ne', e0, e0]
      push_cast
      ring
    have h2 : log (1 + 1.37 / level (j + 3)) ≤ 0.1169 := by
      have h3 : 1.37 / level (j + 3) ≤ 0.1169 := by
        rw [div_le_iff₀ (by linarith [level_ge (j + 3)]), e0]
        linarith
      have h4 : 0 < level (j + 3) := by linarith [level_ge (j + 3)]
      linarith [log_le_sub_one_of_pos (by positivity : 0 < 1 + 1.37 / level (j + 3))]
    have h5 : log (12 * 3 ^ (j + 1 + 3)) = log (12 * 3 ^ (j + 3)) + log 3 := by
      rw [← log_mul (by positivity) (by norm_num)]
      congr 1
      ring
    have h6 : 0 < level (j + 3) := by linarith [level_ge (j + 3)]
    have h7 : log (level (j + 1 + 3)) =
        log (level (j + 3)) + log (1 + 1.37 / level (j + 3)) := by
      rw [h1, log_mul (by positivity) (by positivity)]
    have h8 : level (j + 1 + 3) = level (j + 3) + 1.37 := by rw [e0, e0]; push_cast; ring
    rw [h7, h5, h8]
    have := log_three_le
    push_cast at ih ⊢
    norm_num at this h2 ih ⊢
    linarith

theorem exponent_le (j : ℕ) :
    exponent (share j) (rate j) (rate' j) ≤ -((j + 1 : ℕ) : ℝ) / 2500 := by
  rw [exponent_eq, log_share]
  match j with
  | 0 =>
    have h1 := log_le_pow (by norm_num : (0 : ℝ) < 861 / 110) 1 3 (by norm_num)
    have h2 := log_le_pow (by norm_num : (0 : ℝ) < 12) 12 43 (by norm_num)
    have e1 : level 0 / (1 - share 0) = 861 / 110 := by norm_num [share, level]
    rw [e1]
    norm_num [share, level] at h1 h2 ⊢
    linarith
  | 1 =>
    have h1 := log_le_pow (by norm_num : (0 : ℝ) < 79668 / 8750) 11 35 (by norm_num)
    have h2 := log_le_pow (by norm_num : (0 : ℝ) < 36) 6 31 (by norm_num)
    have e1 : level 1 / (1 - share 1) = 79668 / 8750 := by norm_num [share, level]
    rw [e1]
    norm_num [share, level] at h1 h2 ⊢
    linarith
  | 2 =>
    have h1 := log_le_pow (by norm_num : (0 : ℝ) < 22356 / 2140) 8 27 (by norm_num)
    have h2 := log_le_pow (by norm_num : (0 : ℝ) < 108) 4 27 (by norm_num)
    have e1 : level 2 / (1 - share 2) = 22356 / 2140 := by norm_num [share, level]
    rw [e1]
    norm_num [share, level] at h1 h2 ⊢
    linarith
  | j + 3 =>
    refine le_trans ?_ (late j)
    have h0 := share_pos (j + 3)
    have h1 : 0 < 1 - share (j + 3) := by linarith [share_le (j + 3)]
    have h2 : 0 < level (j + 3) := by linarith [level_ge (j + 3)]
    have h3 : 1 ≤ log (level (j + 3)) := by
      rw [le_log_iff_exp_le h2]
      linarith [exp_one_lt_d9, level_ge (j + 3)]
    have h4 : (1 - share (j + 3)) * -log (1 - share (j + 3)) ≤ share (j + 3) := by
      have h5 := log_le_sub_one_of_pos (inv_pos.2 h1)
      rw [log_inv] at h5
      have h6 := mul_le_mul_of_nonneg_left h5 h1.le
      rw [mul_sub, mul_inv_cancel₀ h1.ne'] at h6
      linarith
    rw [log_div h2.ne' h1.ne']
    nlinarith [mul_le_mul_of_nonneg_left h3 h0.le]

/-- `d` times a bound for the mean score that a label gets from the stages. -/
def gain (J : ℕ) : ℝ := ∑ j ∈ range J, rate j / 2 / 11 ^ j

theorem gain_nonneg (J : ℕ) : 0 ≤ gain J :=
  sum_nonneg fun j _ ↦ by have := rate_pos j; positivity

theorem gain_le (J : ℕ) : gain J ≤ 128.403 := by
  have h (J : ℕ) : gain (J + 2) = 11299461 / 88000 -
      12 * (3 / 11) ^ (J + 2) * ((7.61 + 1.37 * (J + 2)) * (11 / 8) + 1.37 * (33 / 64)) := by
    induction J with
    | zero => norm_num [gain, sum_range_succ, rate, level]
    | succ J ih =>
      have e : level (J + 2) = 7.61 + 1.37 * (J + 2) := by simp [level]
      have e' : gain (J + 1 + 2) = gain (J + 2) + rate (J + 2) / 2 / 11 ^ (J + 2) :=
        sum_range_succ _ _
      rw [e', ih, rate, e, show J + 1 + 2 = J + 2 + 1 by ring, pow_succ _ (J + 2), div_pow]
      push_cast
      field_simp
      ring
  have h1 : gain J ≤ gain (J + 2) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ ↦ by
      have := rate_pos j
      positivity
  have h2 : (0 : ℝ) ≤ 12 * (3 / 11) ^ (J + 2) *
      ((7.61 + 1.37 * (J + 2)) * (11 / 8) + 1.37 * (33 / 64)) := by positivity
  rw [h] at h1
  have h3 : (11299461 / 88000 : ℝ) ≤ 128.403 := by norm_num
  linarith

theorem exp_exponent_le {N : ℕ} (hN : 5000 ≤ N) (j : ℕ) :
    exp (N * exponent (share j) (rate j) (rate' j)) ≤ (1 / 4) ^ (j + 1) := by
  have h1 : exp (-2) ≤ 1 / 4 := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_gt_two]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h1 (j + 1))
  rw [← exp_natCast_mul, exp_le_exp]
  have h2 := mul_le_mul_of_nonneg_left (exponent_le j) (Nat.cast_nonneg (α := ℝ) N)
  have h3 : (5000 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end

end ConstantNine
