module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import ConstantTen.Stage

@[expose] public section

/-!
# The stages

Stage `j` leaves at most the share `share j = 1 / (12 * 3 ^ j)` of the rows without a mark. The
stages take place in the order `J - 1, …, 1, 0`.
-/

namespace ConstantTen

open Finset Real

noncomputable section

def share (j : ℕ) : ℝ := 1 / (12 * 3 ^ j)

/-- Half of `rate j * share j`. -/
def level (j : ℕ) : ℝ := if j = 0 then 1053 / 100 else 3 * j + 43 / 4

def rate (j : ℕ) : ℝ := 24 * 3 ^ j * level j

theorem share_pos (j : ℕ) : 0 < share j := by unfold share; positivity

theorem level_ge (j : ℕ) : 10 ≤ level j := by
  unfold level
  split_ifs
  · norm_num
  · linarith [Nat.cast_nonneg (α := ℝ) j]

theorem rate_ge (j : ℕ) : 11 ≤ rate j := by
  have h1 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := j)
  have h2 := level_ge j
  unfold rate
  nlinarith

/-- The exponent in terms of `log (rate j / 2)`. -/
theorem exponent_eq (j : ℕ) : exponent (share j) (rate j) =
    -level j + (1 - share j) * (log 2 + 2 * log (rate j / 2)) + share j * log (51 / 50) + 1 +
      1 / rate j := by
  have hr : 0 < rate j := by linarith [rate_ge j]
  have e1 : rate j * share j / 2 = level j := by unfold rate share; field_simp; ring
  have e2 : rate j ^ 2 / 102 = 2 * (rate j / 2) ^ 2 / 51 := by ring
  rw [exponent, e1, e2, log_div (by positivity) (by norm_num),
    log_mul (by norm_num) (by positivity), log_pow,
    log_div (by norm_num : (51 : ℝ) ≠ 0) (by norm_num)]
  push_cast
  ring

/-- An upper bound for a logarithm from the nearest power of two. -/
theorem log_le {x : ℝ} (hx : 0 < x) (m : ℕ) : log x ≤ m * 0.6931471808 + (x / 2 ^ m - 1) := by
  have h1 : log x = m * log 2 + log (x / 2 ^ m) := by
    rw [log_div hx.ne' (by positivity), log_pow]; ring
  have h2 := log_le_sub_one_of_pos (by positivity : 0 < x / 2 ^ m)
  have h3 := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) m)
  linarith

theorem log_three_le : log 3 ≤ 1.1023 := by
  have h1 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; norm_num
  have h2 := log_le (by norm_num : (0 : ℝ) < 9) 3
  norm_num at h1 h2 ⊢
  linarith

theorem log_step : log (51 / 50) ≤ 0.02 := by
  have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 51 / 50)
  norm_num at this ⊢
  linarith

/-- From the third stage on it is enough to drop the factor `1 - share j`. -/
theorem late (j : ℕ) :
    log 2 + 2 * log (rate (j + 2) / 2) ≤ level (j + 2) - 1.03 - j / 250 := by
  induction j with
  | zero =>
    have h1 := log_two_lt_d9
    have h2 := log_le (by norm_num : (0 : ℝ) < 1809) 11
    have h3 : rate (0 + 2) / 2 = 1809 := by norm_num [rate, level]
    rw [h3]
    norm_num [level] at h1 h2 ⊢
    linarith
  | succ j ih =>
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e1 : level (j + 2) = 3 * j + 67 / 4 := by simp [level]; ring
    have e2 : level (j + 1 + 2) = 3 * j + 79 / 4 := by simp [level]; ring
    have e3 : rate (j + 1 + 2) / 2 = rate (j + 2) / 2 * (3 * (1 + 3 / (3 * j + 67 / 4))) := by
      rw [rate, rate, e1, e2]
      field_simp
      ring
    have h1 : 0 < rate (j + 2) := by linarith [rate_ge (j + 2)]
    have h2 : log (1 + 3 / (3 * j + 67 / 4)) ≤ 12 / 67 := by
      have h3 := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 3 / (3 * j + 67 / 4))
      have h4 : (3 : ℝ) / (3 * j + 67 / 4) ≤ 12 / 67 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    rw [e3, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity), e2]
    rw [e1] at ih
    have := log_three_le
    push_cast
    norm_num at this ⊢
    linarith

theorem exponent_le (j : ℕ) : exponent (share j) (rate j) ≤ -((j + 1 : ℕ) : ℝ) / 250 := by
  have l2 := log_two_lt_d9
  have l3 := log_step
  rw [exponent_eq]
  match j with
  | 0 =>
    have h1 := log_le (by norm_num : (0 : ℝ) < 126.36) 7
    have e1 : rate 0 / 2 = 126.36 := by norm_num [rate, level]
    have e2 : rate 0 = 252.72 := by norm_num [rate, level]
    rw [e1, e2]
    norm_num [share, level] at h1 l2 l3 ⊢
    linarith
  | 1 =>
    have h1 := log_le (by norm_num : (0 : ℝ) < 495) 9
    have e1 : rate 1 / 2 = 495 := by norm_num [rate, level]
    have e2 : rate 1 = 990 := by norm_num [rate, level]
    rw [e1, e2]
    norm_num [share, level] at h1 l2 l3 ⊢
    linarith
  | j + 2 =>
    have h1 := late j
    have h2 : share (j + 2) ≤ 1 / 108 := by
      unfold share
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := j)
      apply one_div_le_one_div_of_le (by norm_num)
      rw [pow_add]
      linarith
    have h3 := share_pos (j + 2)
    have h4 : 1 / rate (j + 2) ≤ 1 / 1000 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := j)
      have := level_ge (j + 2)
      rw [rate, pow_add]
      nlinarith
    have h5 : 0 ≤ log 2 + 2 * log (rate (j + 2) / 2) := by
      have := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      have := log_nonneg (by linarith [rate_ge (j + 2)] : 1 ≤ rate (j + 2) / 2)
      linarith
    have h6 : 0 ≤ share (j + 2) * (log 2 + 2 * log (rate (j + 2) / 2)) := by positivity
    have h7 : share (j + 2) * log (51 / 50) ≤ 1 / 108 * 0.02 :=
      mul_le_mul h2 l3 (log_nonneg (by norm_num)) (by norm_num)
    push_cast
    linarith

/-- The sum of the shares. -/
def loss (J : ℕ) : ℝ := ∑ j ∈ range J, share j

theorem loss_le (J : ℕ) : loss J ≤ 1 / 8 := by
  have h : loss J = (1 - (1 / 3) ^ J) / 8 := by
    induction J with
    | zero => simp [loss]
    | succ J ih =>
      rw [loss, sum_range_succ, ← loss, ih, share, pow_succ, one_div_pow]
      field_simp
      ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 3) ^ J := by positivity
  linarith

/-- `d` times a bound for the mean score that a label gets from the stages. -/
def gain (J : ℕ) : ℝ := ∑ j ∈ range J, rate j / 2 / 11 ^ j

theorem gain_nonneg (J : ℕ) : 0 ≤ gain J :=
  sum_nonneg fun j _ ↦ by have := rate_ge j; positivity

theorem gain_le (J : ℕ) : gain J ≤ 193.2975 := by
  have h (J : ℕ) : gain (J + 1) =
      193.2975 - 12 * (3 / 11) ^ (J + 1) * ((3 * (J + 1) + 43 / 4) * (11 / 8) + 99 / 64) := by
    induction J with
    | zero => norm_num [gain, rate, level]
    | succ J ih =>
      rw [gain, sum_range_succ, ← gain, ih, rate, level,
        ite_eq_right (Nat.succ_ne_zero J), pow_succ _ (J + 1), div_pow]
      push_cast
      field_simp
      ring
  cases J with
  | zero => norm_num [gain]
  | succ J =>
    rw [h]
    have : (0 : ℝ) ≤ 12 * (3 / 11) ^ (J + 1) * ((3 * (J + 1) + 43 / 4) * (11 / 8) + 99 / 64) := by
      positivity
    linarith

/-- A lower bound for the probability that all stages succeed. -/
def survive (J : ℕ) : ℝ := (1 + (1 / 4) ^ J) / 2

theorem survive_step (J : ℕ) : survive (J + 1) ≤ (1 - (1 / 4) ^ (J + 1)) * survive J := by
  have h0 : (0 : ℝ) ≤ (1 / 4) ^ J := by positivity
  have h1 : (1 / 4 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold survive
  rw [pow_succ]
  nlinarith

theorem exp_exponent_le {N : ℕ} (hN : 500 ≤ N) (j : ℕ) :
    exp (N * exponent (share j) (rate j)) ≤ (1 / 4) ^ (j + 1) := by
  have h1 : exp (-2) ≤ 1 / 4 := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_gt_two]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h1 (j + 1))
  rw [← exp_natCast_mul, exp_le_exp]
  have h2 := mul_le_mul_of_nonneg_left (exponent_le j) (Nat.cast_nonneg (α := ℝ) N)
  have h3 : (500 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end

end ConstantTen
