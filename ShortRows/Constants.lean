module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The numbers of marks

With `n` rows the marks of stage `j < n` (counted from `0`) have rate `6 (j + 5) 2 ^ (j + 1)`, and
the marks for the first transversal have rate `64 n ^ 2`. This file has the numerical estimates.
-/

@[expose] public section

namespace ShortRows

open Finset

/-- The rate of the marks number `j`: the stages are `j < n`, the first transversal uses `j ≥ n`. -/
noncomputable def markRate (n j : ℕ) : ℝ := if j < n then 6 * (j + 5) * 2 ^ (j + 1) else 64 * n ^ 2

theorem one_le_markRate {n : ℕ} (hn : 0 < n) (j : ℕ) : 1 ≤ markRate n j := by
  unfold markRate
  split_ifs
  · have : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ one_le_two
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem exp_neg_three_le : Real.exp (-3) ≤ 1 / 20 := by
  have h : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h3 : (20 : ℝ) ≤ Real.exp 3 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
      _ ≤ _ := by gcongr
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h3

theorem stage_base (j : ℕ) :
    144 * ((j : ℝ) + 5) ^ 2 * 4 ^ j * (1 / 20) ^ (j + 4) ≤ (3 / 8) ^ (j + 2) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have h1 : ((j : ℝ) + 1 + 5) ^ 2 ≤ 36 / 25 * ((j : ℝ) + 5) ^ 2 := by nlinarith
    push_cast
    calc 144 * ((j : ℝ) + 1 + 5) ^ 2 * 4 ^ (j + 1) * (1 / 20) ^ (j + 1 + 4)
        ≤ 144 * (36 / 25 * ((j : ℝ) + 5) ^ 2) * 4 ^ (j + 1) * (1 / 20) ^ (j + 1 + 4) := by gcongr
      _ = 144 * ((j : ℝ) + 5) ^ 2 * 4 ^ j * (1 / 20) ^ (j + 4) * (36 / 125) := by ring
      _ ≤ (3 / 8) ^ (j + 2) * (3 / 8) := mul_le_mul ih (by norm_num) (by norm_num) (by positivity)
      _ = _ := by ring

/-- The failure probability of stage `j`. -/
theorem stage_fail {n d j : ℕ} (hd : 0 < d) (hj : j < n) :
    Real.exp (3 * n) * markRate n j ^ (2 * n) *
      Real.exp (-(markRate n j * ((n : ℝ) / 2 ^ (j + 1) * d) / (2 * d))) ≤ (3 / 8) ^ (j + 2) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hs : markRate n j = 6 * (j + 5) * 2 ^ (j + 1) := ite_eq_left hj
  have e : Real.exp (3 * n) * markRate n j ^ (2 * n) *
      Real.exp (-(markRate n j * ((n : ℝ) / 2 ^ (j + 1) * d) / (2 * d)))
      = (144 * ((j : ℝ) + 5) ^ 2 * 4 ^ j * Real.exp (-3) ^ (j + 4)) ^ n := by
    have e1 : -(markRate n j * ((n : ℝ) / 2 ^ (j + 1) * d) / (2 * d))
        = n * -(3 * ((j : ℝ) + 5)) := by
      rw [hs]; field_simp; ring
    have e2 : (3 * n : ℝ) = n * 3 := by ring
    rw [e1, e2, Real.exp_natCast_mul, Real.exp_natCast_mul, pow_mul, ← mul_pow, ← mul_pow]
    congr 1
    have e3 : Real.exp (-3) ^ (j + 4) = Real.exp 3 * Real.exp (-(3 * ((j : ℝ) + 5))) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [e3, hs, show (4 : ℝ) ^ j = (2 ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    ring
  rw [e]
  have h1 : 144 * ((j : ℝ) + 5) ^ 2 * 4 ^ j * Real.exp (-3) ^ (j + 4) ≤ (3 / 8) ^ (j + 2) := by
    refine le_trans ?_ (stage_base j)
    gcongr
    exact exp_neg_three_le
  calc _ ≤ ((3 / 8 : ℝ) ^ (j + 2)) ^ n := by gcongr
    _ ≤ _ := pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by omega)

theorem first_base (n : ℕ) :
    4096 * ((n : ℝ) + 1) ^ 4 * Real.exp (3 - 16 * (n + 1)) ≤ 1 / 50 := by
  have h3 := exp_neg_three_le
  have h0 := (Real.exp_pos (-3)).le
  induction n with
  | zero =>
    have h1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have e : Real.exp (3 - 16 * ((0 : ℕ) + 1)) = Real.exp (-3) ^ 4 * Real.exp (-1) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    rw [e]
    calc _ ≤ 4096 * (((0 : ℕ) : ℝ) + 1) ^ 4 * ((1 / 20) ^ 4 * (1 / 2)) := by gcongr
      _ ≤ _ := by norm_num
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have e : Real.exp (3 - 16 * (((n + 1 : ℕ) : ℝ) + 1))
        = Real.exp (3 - 16 * (n + 1)) * Real.exp (-16) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have h16 : Real.exp (-16) ≤ 1 / 16 := by
      calc Real.exp (-16) ≤ Real.exp (-3) := by gcongr; norm_num
        _ ≤ _ := h3.trans (by norm_num)
    have h2 : (((n + 1 : ℕ) : ℝ) + 1) ^ 4 ≤ 16 * ((n : ℝ) + 1) ^ 4 := by
      calc (((n + 1 : ℕ) : ℝ) + 1) ^ 4 ≤ (2 * ((n : ℝ) + 1)) ^ 4 := by
            gcongr; push_cast; linarith
        _ = _ := by ring
    rw [e]
    calc _ ≤ 4096 * (16 * ((n : ℝ) + 1) ^ 4) * (Real.exp (3 - 16 * (n + 1)) * (1 / 16)) := by
          gcongr
      _ = 4096 * ((n : ℝ) + 1) ^ 4 * Real.exp (3 - 16 * (n + 1)) := by ring
      _ ≤ _ := ih

/-- The failure probability of the first and third marks for the first transversal. -/
theorem first_fail {n d j : ℕ} (hd : 0 < d) (hn : 0 < n) (hj : n ≤ j) :
    Real.exp (3 * n) * markRate n j ^ (2 * n) *
      Real.exp (-(markRate n j * ((d : ℝ) / 2) / (2 * d))) ≤ 1 / 50 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have hs : markRate n j = 64 * n ^ 2 := ite_eq_right (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : Real.exp (3 * (m + 1 : ℕ)) * markRate (m + 1) j ^ (2 * (m + 1)) *
      Real.exp (-(markRate (m + 1) j * ((d : ℝ) / 2) / (2 * d)))
      = (4096 * ((m : ℝ) + 1) ^ 4 * Real.exp (3 - 16 * (m + 1))) ^ (m + 1) := by
    have e1 : -(markRate (m + 1) j * ((d : ℝ) / 2) / (2 * d))
        = (m + 1 : ℕ) * -(16 * ((m : ℝ) + 1)) := by
      rw [hs]; push_cast; field_simp; ring
    have e2 : (3 * (m + 1 : ℕ) : ℝ) = (m + 1 : ℕ) * 3 := by ring
    rw [e1, e2, Real.exp_natCast_mul, Real.exp_natCast_mul, pow_mul, ← mul_pow, ← mul_pow, hs,
      sub_eq_add_neg, Real.exp_add]
    congr 1
    push_cast; ring
  rw [e]
  have h := first_base m
  calc _ ≤ (1 / 50 : ℝ) ^ (m + 1) := by gcongr
    _ ≤ _ := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)

theorem sum_stage_fail (m : ℕ) : ∑ j ∈ range m, (3 / 8 : ℝ) ^ (j + 2) ≤ 9 / 40 := by
  have : ∀ m, ∑ j ∈ range m, (3 / 8 : ℝ) ^ (j + 2) = 9 / 40 - 9 / 40 * (3 / 8) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  rw [this]
  have : (0 : ℝ) ≤ (3 / 8) ^ m := by positivity
  linarith

theorem sum_stage_rate (m : ℕ) :
    ∑ j ∈ range m, (1 / 3 : ℝ) ^ (j + 1) * (6 * (j + 5) * 2 ^ (j + 1)) ≤ 84 := by
  have : ∀ m : ℕ, ∑ j ∈ range m, (1 / 3 : ℝ) ^ (j + 1) * (6 * (j + 5) * 2 ^ (j + 1))
      = 84 - (2 / 3) ^ m * (12 * m + 84) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, show (2 / 3 : ℝ) = 1 / 3 * 2 by norm_num, mul_pow, mul_pow]
      push_cast; ring
  rw [this]
  have : (0 : ℝ) ≤ (2 / 3) ^ m * (12 * m + 84) := by positivity
  linarith

theorem sq_le_three_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ 4 / 9 * 3 ^ n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num
  · induction n, h using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [pow_succ (3 : ℝ)]; push_cast; nlinarith

/-- The mean weight of a label, up to the factor `1 / (2 d)`. -/
theorem sum_weight_markRate (n : ℕ) :
    ∑ i : Fin (n + 3), (1 / 3 : ℝ) ^ (min (i : ℕ) n + 1) * markRate n i ≤ 114 := by
  rw [Fin.sum_univ_eq_sum_range fun i ↦ (1 / 3 : ℝ) ^ (min i n + 1) * markRate n i,
    sum_range_succ, sum_range_succ, sum_range_succ]
  have h1 : ∑ i ∈ range n, (1 / 3 : ℝ) ^ (min i n + 1) * markRate n i ≤ 84 := by
    refine le_trans (le_of_eq (sum_congr rfl fun i hi ↦ ?_)) (sum_stage_rate n)
    have hi' := mem_range.mp hi
    rw [min_eq_left hi'.le, markRate, ite_eq_left hi']
  have h2 : ∀ i, n ≤ i → (1 / 3 : ℝ) ^ (min i n + 1) * markRate n i ≤ 256 / 27 := by
    intro i hi
    rw [min_eq_right hi, markRate, ite_eq_right (by omega), pow_succ, one_div_pow]
    have := sq_le_three_pow n
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    rw [show 1 / 3 ^ n * (1 / 3) * (64 * (n : ℝ) ^ 2) = 64 / 3 * n ^ 2 / 3 ^ n by ring,
      div_le_iff₀ h3]
    linarith
  have := h2 n le_rfl
  have := h2 (n + 1) (by omega)
  have := h2 (n + 2) (by omega)
  linarith

end ShortRows
