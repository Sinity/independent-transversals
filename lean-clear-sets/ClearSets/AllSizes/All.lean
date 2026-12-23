module

public import ClearSets.AllSizes.Main
public import ClearSets.AllSizes.Weighted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One bound for all numbers of rows

* `loss_all`: for all `m`, the mean number of sets of `m` clear rows is at least
  `n.choose m / 2 ^ m` times `640000 ^ (-m ^ 2 / n)`. For `m > n / 2` this is the bound for `m = n`
  in another form. The number `640000 = 40 ^ 4 / 4` makes both bounds equal at `m = n / 2`.
-/

@[expose] public section

namespace ClearSets

open Finset
open scoped Classical

/-- The comparison for more than half of the rows. -/
lemma rpow_le_pow {m n : ℕ} (hn : 0 < n) (hm : n ≤ 2 * m) :
    1 / 2 ^ m * (640000 : ℝ) ^ (-((m : ℝ) ^ 2 / n)) ≤ (1 / 40) ^ n := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hm
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l1 : Real.log 2 ≤ Real.log 40 := Real.log_le_log (by norm_num) (by norm_num)
  have e1 : Real.log 640000 = 4 * Real.log 40 - 2 * Real.log 2 := by
    have h1 : Real.log (640000 * 2 ^ 2) = Real.log (40 ^ 4) := by norm_num
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have key : n * Real.log 40 ≤ m * Real.log 2 + (m : ℝ) ^ 2 / n * Real.log 640000 := by
    rw [e1, ← sub_nonneg]
    have h1 : m * Real.log 2 + (m : ℝ) ^ 2 / n * (4 * Real.log 40 - 2 * Real.log 2) -
        n * Real.log 40 = (2 * m - n) * ((2 * m + n) * Real.log 40 - m * Real.log 2) / n := by
      field_simp
      ring
    rw [h1]
    refine div_nonneg (mul_nonneg (by linarith) ?_) n0.le
    have h2 : m * Real.log 2 ≤ (2 * m + n) * Real.log 40 :=
      mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) m]) l1 l0.le (by positivity)
    linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num), Real.log_pow,
    one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]
  linarith

/-- **All numbers of rows.** -/
theorem loss_all {J W : Type*} [Fintype J] [Fintype W] {ν : J → W → ℝ}
    {H : SimpleGraph (J × W)} (h : System ν H) (m : ℕ) :
    ((Fintype.card J).choose m : ℝ) / 2 ^ m * (640000 : ℝ) ^ (-((m : ℝ) ^ 2 / Fintype.card J)) ≤
      moment ν H univ m := by
  rcases le_or_gt (2 * m) (Fintype.card J) with h1 | h1
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (loss_le_moment h h1)
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by norm_num)
      (neg_nonpos.mpr (by positivity))
  · rcases Nat.eq_zero_or_pos (Fintype.card J) with h2 | h2
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div, zero_mul]
      exact moment_nonneg h.law univ m
    refine le_trans ?_ (Weighted.all_le_moment h m)
    rw [div_eq_mul_one_div, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_le_pow h2 h1.le) (Nat.cast_nonneg _)

end ClearSets
