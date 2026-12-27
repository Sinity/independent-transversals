module

public import MoreTransversals.LevelStage
public import ConstantNine.Schedule

@[expose] public section

/-!
# The rates of the nested palettes

At most `share j` of the rows are outside the palette `j`. The shares decrease by the factor
`2 / 3`, and `share j * rate j = level j` grows linearly.
-/

namespace Palette

open Finset Real
open ConstantNine (cost log_le_pow)

noncomputable section

def share (j : ℕ) : ℝ := 0.094 / 1.5 ^ j

def level (j : ℕ) : ℝ := 7.9 + 0.48 * j

def rate (j : ℕ) : ℝ := level j / share j

/-- The rate for the comparison. -/
def rate' (j : ℕ) : ℝ := (1 - share j) / share j

/-- The bound for the weighted sum of the later rates. -/
def later (j : ℕ) : ℝ := 1.5 ^ j * (150 + 7.06 * j)

theorem share_pos (j : ℕ) : 0 < share j := by unfold share; positivity

theorem share_succ (j : ℕ) : share (j + 1) = share j / 1.5 := by
  unfold share; rw [pow_succ]; field_simp

theorem share_le (j : ℕ) : share j ≤ 0.094 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

theorem level_ge (j : ℕ) : 7.9 ≤ level j := by
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold level
  linarith

theorem later_pos (j : ℕ) : 0 < later j := by unfold later; positivity

theorem rate_pos (j : ℕ) : 0 < rate j := div_pos (by linarith [level_ge j]) (share_pos j)

theorem rate'_pos (j : ℕ) : 0 < rate' j := div_pos (by linarith [share_le j]) (share_pos j)

theorem rate_eq (j : ℕ) : rate j = 1.5 ^ j * (level j / 0.094) := by
  unfold rate share; field_simp

theorem rate_mono (j : ℕ) : rate j ≤ rate (j + 1) := by
  rw [rate_eq, rate_eq, pow_succ]
  have h1 : level (j + 1) = level j + 0.48 := by unfold level; push_cast; ring
  have h2 := level_ge j
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_div_assoc]
  gcongr
  linarith

theorem later_tail (j : ℕ) :
    rate (j + 1) - rate j + (2.35 : ℝ)⁻¹ * later (j + 1) ≤ later j := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e : later j - (rate (j + 1) - rate j + (2.35 : ℝ)⁻¹ * later (j + 1)) = 1.5 ^ j *
      ((150 + 7.06 * j) - (1.5 * (level (j + 1) / 0.094) - level j / 0.094) -
        (2.35 : ℝ)⁻¹ * (1.5 * (150 + 7.06 * (j + 1)))) := by
    rw [rate_eq, rate_eq, later, later, pow_succ]
    push_cast
    ring
  have h1 : 0 ≤ (150 + 7.06 * (j : ℝ)) - (1.5 * (level (j + 1) / 0.094) - level j / 0.094) -
      (2.35 : ℝ)⁻¹ * (1.5 * (150 + 7.06 * (j + 1))) := by
    unfold level
    push_cast
    norm_num
    linarith
  have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 1.5 ^ j) h1
  linarith

theorem gap_eq (j : ℕ) : rate j - rate' j = (level j - 1) / share j + 1 := by
  have := share_pos j
  unfold rate rate'
  field_simp
  ring

theorem gap_ge (j : ℕ) : 6.9 / share j ≤ rate j - rate' j := by
  have h0 := share_pos j
  have h1 : 6.9 / share j ≤ (level j - 1) / share j := by gcongr; linarith [level_ge j]
  rw [gap_eq]
  linarith

theorem inv_share_ge (j : ℕ) : 10 ≤ 1 / share j := by
  rw [le_div_iff₀ (share_pos j)]
  linarith [share_le j]

theorem gap_ge' (j : ℕ) : 17 ≤ rate j - rate' j := by
  have h1 := gap_ge j
  have h2 := inv_share_ge j
  have e : 6.9 / share j = 6.9 * (1 / share j) := by ring
  linarith

theorem cost_eq (j : ℕ) : cost (2 * rate j) (2 * rate' j) =
    2 * log (level j) - log (share j) - log (1 - share j) + 1 / 100000 := by
  have h0 := share_pos j
  have h1 : 0 < 1 - share j := by linarith [share_le j]
  have h2 : 0 < level j := by linarith [level_ge j]
  have e : (2 * rate j) ^ 2 / (2 * (2 * rate' j)) = level j ^ 2 / (share j * (1 - share j)) := by
    unfold rate rate'
    field_simp
  rw [cost, e, log_div (by positivity) (by positivity), log_pow, log_mul h0.ne' h1.ne']
  push_cast
  ring

theorem log_level_ge (j : ℕ) : 2 ≤ log (level j) := by
  rw [le_log_iff_exp_le (by linarith [level_ge j])]
  have h1 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  rw [h1]
  nlinarith [exp_one_lt_d9, exp_one_gt_two, level_ge j]

theorem neg_log_ge (j : ℕ) : 0 ≤ -log (share j) := by
  linarith [log_nonpos (share_pos j).le (by linarith [share_le j])]

theorem neg_log_ge' (j : ℕ) : 0 ≤ -log (1 - share j) := by
  linarith [log_nonpos (by linarith [share_le j] : (0 : ℝ) ≤ 1 - share j)
    (by linarith [share_pos j])]

theorem cost_nonneg (j : ℕ) : 0 ≤ cost (2 * rate j) (2 * rate' j) := by
  rw [cost_eq]
  linarith [log_level_ge j, neg_log_ge j, neg_log_ge' j]

theorem theta_nonneg (j : ℕ) : 0 ≤ cost (2 * rate j) (2 * rate' j) + (rate j - rate' j) -
    log (2 * later j) + log (share j) - log (1 - share j) := by
  have h0 := share_pos j
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx : (1 : ℝ) ≤ 1.5 ^ j := one_le_pow₀ (by norm_num)
  have h1 : log (2 * later j) ≤ 6 + (1.5 ^ j - 1) + 0.05 * j := by
    have e : 2 * later j = 300 * (1.5 ^ j * (1 + 7.06 / 150 * j)) := by unfold later; ring
    rw [e, log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity)]
    have a1 := log_le_pow (by norm_num : (0 : ℝ) < 300) 1 8 (by norm_num)
    have a2 := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1.5 ^ j)
    have a3 : log (1 + 7.06 / 150 * j) ≤ 7.06 / 150 * j := by
      linarith [log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 7.06 / 150 * j)]
    norm_num at a1
    linarith
  have h2 : 6.9 / share j ≤ rate j - rate' j := gap_ge j
  have h3 : 6.9 / share j = 6.9 / 0.094 * 1.5 ^ j := by unfold share; field_simp
  have h4 : 1 + (j : ℝ) * 0.5 ≤ 1.5 ^ j := by
    have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 0.5) j
    norm_num at this ⊢
    linarith
  rw [h3] at h2
  rw [cost_eq]
  have h5 := log_level_ge j
  have h6 := neg_log_ge' j
  norm_num at h1 h2 h4 ⊢
  linarith

/-- The exponent in terms of the shares and levels. -/
theorem expo_eq (j : ℕ) :
    expo (share j) (2 * share j) (rate j) (rate' j) (later j) 2.35 =
      (1 - share j) * (2 * log (level j) + 1 + 1 / 100000) - log (share j) -
        2 * (1 - share j) * log (1 - share j) - level j +
        share j * (log (2 * later j) + 2 * log 2.35) := by
  have h0 := share_pos j
  have e : share j * ((level j - 1) / share j + 1) = level j - 1 + share j := by field_simp
  rw [expo, cost_eq, gap_eq]
  linear_combination -e

/-- The part of the exponent with the later palettes, from stage four on. -/
theorem share_part (i : ℕ) :
    share (i + 4) * (log (2 * later (i + 4)) + 2 * log 2.35 + 1 - 2 * log (level (i + 4))) ≤
      0.106 := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hx : 1 + (i : ℝ) * 0.5 ≤ 1.5 ^ i := by
    have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 0.5) i
    norm_num at this ⊢
    linarith
  have h1 : log (2 * later (i + 4)) + 2 * log 2.35 + 1 - 2 * log (level (i + 4)) ≤
      5.66 + 0.45 * i := by
    have e1 : 2 * later (i + 4) = 1.5 ^ i * (356.48 * 5.0625 * (1 + 7.06 / 178.24 * i)) := by
      unfold later
      rw [pow_add]
      push_cast
      ring
    have a1 := log_le_pow (by norm_num : (0 : ℝ) < 1.5) 12 7 (by norm_num)
    have a2 := log_le_pow (by norm_num : (0 : ℝ) < 356.48 * 5.0625) 5 54 (by norm_num)
    have a3 : log (1 + 7.06 / 178.24 * i) ≤ 7.06 / 178.24 * i := by
      linarith [log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 7.06 / 178.24 * i)]
    have a4 := log_le_pow (by norm_num : (0 : ℝ) < 2.35) 13 16 (by norm_num)
    have a5 : -log (level (i + 4)) ≤ -2.283 := by
      have b1 : (9.82 : ℝ) ≤ level (i + 4) := by unfold level; push_cast; linarith
      have b2 := log_le_log (by norm_num) b1
      have b3 := log_le_pow (by norm_num : (0 : ℝ) < 1 / 9.82 * 16) 10 7 (by norm_num)
      rw [log_mul (by norm_num) (by norm_num), one_div, log_inv,
        show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow] at b3
      have b4 := log_two_gt_d9
      norm_num at b3 b4 b2 ⊢
      linarith
    rw [e1, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
      log_pow]
    have a6 := mul_le_mul_of_nonneg_left a1 hi
    norm_num at a2 a3 a4 a5 a6 ⊢
    linarith
  have h2 : share (i + 4) = 0.094 / 1.5 ^ 4 / 1.5 ^ i := by
    unfold share; rw [pow_add]; field_simp
  refine (mul_le_mul_of_nonneg_left h1 (share_pos _).le).trans ?_
  rw [h2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  norm_num at hx ⊢
  linarith

theorem expo_le (j : ℕ) : expo (share j) (2 * share j) (rate j) (rate' j) (later j) 2.35 ≤
    -((j + 1 : ℕ) : ℝ) / 250 := by
  rw [expo_eq]
  have w := log_le_pow (by norm_num : (0 : ℝ) < 2.35) 13 16 (by norm_num)
  match j with
  | 0 =>
    have h1 := log_le_pow (by norm_num : (0 : ℝ) < 7.9) 1 3 (by norm_num)
    have h2 := log_le_pow (by norm_num : (0 : ℝ) < 1 / 0.094) 17 58 (by norm_num)
    have h3 := log_le_pow (by norm_num : (0 : ℝ) < 1 / 0.906) 7 1 (by norm_num)
    have h4 := log_le_pow (by norm_num : (0 : ℝ) < 300) 13 107 (by norm_num)
    rw [one_div, log_inv] at h2 h3
    norm_num [share, level, later] at w h1 h2 h3 h4 ⊢
    linarith
  | 1 =>
    have h1 := log_le_pow (by norm_num : (0 : ℝ) < 8.38) 15 46 (by norm_num)
    have h2 := log_le_pow (by norm_num : (0 : ℝ) < 1.5 / 0.094) 1 4 (by norm_num)
    have h3 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 - 0.094 / 1.5)⁻¹)
    have h4 := log_le_pow (by norm_num : (0 : ℝ) < 2 * (1.5 * 157.06)) 8 71 (by norm_num)
    rw [← inv_div, log_inv] at h2
    rw [log_inv] at h3
    norm_num [share, level, later] at w h1 h2 h3 h4 ⊢
    linarith
  | 2 =>
    have h1 := log_le_pow (by norm_num : (0 : ℝ) < 8.86) 7 22 (by norm_num)
    have h2 := log_le_pow (by norm_num : (0 : ℝ) < 2.25 / 0.094) 5 23 (by norm_num)
    have h3 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 - 0.094 / 2.25)⁻¹)
    have h4 := log_le_pow (by norm_num : (0 : ℝ) < 2 * (2.25 * 164.12)) 2 19 (by norm_num)
    rw [← inv_div, log_inv] at h2
    rw [log_inv] at h3
    norm_num [share, level, later] at w h1 h2 h3 h4 ⊢
    linarith
  | 3 =>
    have h1 := log_le_pow (by norm_num : (0 : ℝ) < 9.34) 9 29 (by norm_num)
    have h2 := log_le_pow (by norm_num : (0 : ℝ) < 3.375 / 0.094) 6 31 (by norm_num)
    have h3 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 - 0.094 / 3.375)⁻¹)
    have h4 := log_le_pow (by norm_num : (0 : ℝ) < 2 * (3.375 * 171.18)) 6 61 (by norm_num)
    rw [← inv_div, log_inv] at h2
    rw [log_inv] at h3
    norm_num [share, level, later] at w h1 h2 h3 h4 ⊢
    linarith
  | i + 4 =>
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h0 := share_pos (i + 4)
    have h1 : 0 < 1 - share (i + 4) := by linarith [share_le (i + 4)]
    have h2 : 0 < level (i + 4) := by linarith [level_ge (i + 4)]
    have h3 : (1 - share (i + 4)) * -log (1 - share (i + 4)) ≤ share (i + 4) := by
      have h5 := log_le_sub_one_of_pos (inv_pos.2 h1)
      rw [log_inv] at h5
      have h6 := mul_le_mul_of_nonneg_left h5 h1.le
      rw [mul_sub, mul_inv_cancel₀ h1.ne'] at h6
      linarith
    have h4 : log (level (i + 4)) ≤ log 14 - 1 + level (i + 4) / 14 := by
      have := log_le_sub_one_of_pos (by positivity : 0 < level (i + 4) / 14)
      rw [log_div h2.ne' (by norm_num)] at this
      linarith
    have h5 : -log (share (i + 4)) = log (5.0625 / 0.094) + i * log 1.5 := by
      have e : share (i + 4) = (5.0625 / 0.094 * 1.5 ^ i)⁻¹ := by
        unfold share; rw [pow_add]; field_simp; norm_num
      rw [e, log_inv, neg_neg, log_mul (by norm_num) (by positivity), log_pow]
    have a1 := log_le_pow (by norm_num : (0 : ℝ) < 14) 5 19 (by norm_num)
    have a2 := log_le_pow (by norm_num : (0 : ℝ) < 5.0625 / 0.094) 4 23 (by norm_num)
    have a3 := mul_le_mul_of_nonneg_left
      (log_le_pow (by norm_num : (0 : ℝ) < 1.5) 12 7 (by norm_num)) hi
    have h6 := share_part i
    have e : level (i + 4) = 9.82 + 0.48 * i := by unfold level; push_cast; ring
    have key : (1 - share (i + 4)) * (2 * log (level (i + 4)) + 1 + 1 / 100000) -
        log (share (i + 4)) - 2 * (1 - share (i + 4)) * log (1 - share (i + 4)) - level (i + 4) +
        share (i + 4) * (log (2 * later (i + 4)) + 2 * log 2.35) ≤
        2 * log (level (i + 4)) + 1 + 1 / 100000 - log (share (i + 4)) - level (i + 4) +
        share (i + 4) * (log (2 * later (i + 4)) + 2 * log 2.35 + 1 -
          2 * log (level (i + 4))) := by
      have : 0 ≤ share (i + 4) * (1 / 100000) := by positivity
      linarith
    refine key.trans ?_
    rw [e] at h4 ⊢
    rw [e] at h6
    push_cast
    norm_num at a1 a2 a3 h4 h5 h6 ⊢
    linarith

theorem exp_expo_le {N : ℕ} (hN : 5000 ≤ N) (j : ℕ) :
    exp (N * expo (share j) (2 * share j) (rate j) (rate' j) (later j) 2.35) ≤
      (1 / 4) ^ (j + 1) := by
  have h1 : exp (-2) ≤ 1 / 4 := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_gt_two]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le h1 (j + 1))
  rw [← exp_natCast_mul, exp_le_exp]
  have h2 := mul_le_mul_of_nonneg_left (expo_le j) (Nat.cast_nonneg (α := ℝ) N)
  have h3 : (5000 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

end

end Palette
