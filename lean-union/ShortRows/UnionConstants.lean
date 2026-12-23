module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The numbers of marks under the union condition

The marks for the first transversal have rate `startRate ε`, where at most `ε n` rows may stay
empty. The marks of stage `j < J` (counted from `0`) have rate `2 ^ (j + 1) (4 j + 12 + 4 L) / c`
with `L = log (1 / c)`. This file has the numerical estimates.
-/

@[expose] public section

namespace ShortRows

open Finset

/-- The rate of the marks for a transversal in which at most `ε n` rows are empty. -/
noncomputable def startRate (ε : ℝ) : ℝ := 12 / ε * (1 + Real.log (1 / ε))

/-- The rate of the marks number `j`: the stages are `j < J`, the first transversal uses `j = J`. -/
noncomputable def unionRate (c : ℝ) (n J j : ℕ) : ℝ :=
  if j < J then 2 ^ (j + 1) * (4 * j + 12 + 4 * Real.log (1 / c)) / c else startRate (1 / n)

theorem startRate_one_div (n : ℕ) : startRate (1 / n) = 12 * n * (1 + Real.log n) := by
  simp [startRate]

theorem exp_neg_one_le : Real.exp (-1) ≤ 37 / 100 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 1)]
  linarith [Real.exp_one_gt_d9]

theorem log_twelve_lt : Real.log 12 < 2.48491 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

theorem one_le_startRate {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) : 12 ≤ startRate ε := by
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div h0 h1)
  have : 12 ≤ 12 / ε := by rw [le_div_iff₀ h0]; linarith
  unfold startRate; nlinarith

/-- The failure probability of the marks for the first transversal. -/
theorem start_fail {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) {n : ℕ} (hn : 0 < n) :
    2 ^ n * Real.exp (2 * n) * startRate ε ^ (2 * n) * Real.exp (-(startRate ε * (ε * n)))
      ≤ 1 / 50 := by
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div h0 h1)
  have hk0 : 0 ≤ startRate ε := by linarith [one_le_startRate h0 h1]
  set x := Real.log (1 / ε) with hx
  have hexp : Real.exp x = 1 / ε := Real.exp_log (by positivity)
  have hk : startRate ε ≤ Real.exp (Real.log 12 + 2 * x) := by
    have e : Real.exp (Real.log 12 + 2 * x) = 12 * (1 / ε) * Real.exp x := by
      rw [two_mul, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), hexp]; ring
    rw [e]
    calc startRate ε = 12 * (1 / ε) * (x + 1) := by rw [startRate, ← hx]; ring
      _ ≤ _ := by gcongr; exact Real.add_one_le_exp x
  have hbase : 2 * Real.exp 2 * startRate ε ^ 2 * Real.exp (-(12 * (1 + x))) ≤ 1 / 50 := by
    calc _ ≤ Real.exp (Real.log 2) * Real.exp 2 * Real.exp (Real.log 12 + 2 * x) ^ 2 *
          Real.exp (-(12 * (1 + x))) := by rw [Real.exp_log two_pos]; gcongr
      _ = Real.exp (Real.log 2 + 2 + 2 * (Real.log 12 + 2 * x) - 12 * (1 + x)) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
      _ ≤ Real.exp ((4 : ℕ) * -1) := by
          gcongr; push_cast; linarith [log_twelve_lt, Real.log_two_lt_d9]
      _ = Real.exp (-1) ^ 4 := Real.exp_natCast_mul _ _
      _ ≤ (37 / 100) ^ 4 := by gcongr; exact exp_neg_one_le
      _ ≤ _ := by norm_num
  have e : 2 ^ n * Real.exp (2 * n) * startRate ε ^ (2 * n) *
      Real.exp (-(startRate ε * (ε * n)))
      = (2 * Real.exp 2 * startRate ε ^ 2 * Real.exp (-(12 * (1 + x)))) ^ n := by
    have e1 : -(startRate ε * (ε * n)) = n * -(12 * (1 + x)) := by
      rw [startRate, ← hx]; field_simp
    rw [e1, mul_comm (2 : ℝ) (n : ℝ), Real.exp_natCast_mul, Real.exp_natCast_mul, pow_mul,
      ← mul_pow, ← mul_pow, ← mul_pow]
  rw [e]
  calc _ ≤ (1 / 50 : ℝ) ^ n := by gcongr
    _ ≤ _ := pow_le_of_le_one (by norm_num) (by norm_num) hn.ne'

/-- The number of stages. -/
theorem exists_stages {n : ℕ} (hn : 0 < n) : ∃ J : ℕ, (n : ℝ) < 2 ^ J ∧ (2 : ℝ) ^ J ≤ 2 * n := by
  refine ⟨Nat.log 2 n + 1, by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n, ?_⟩
  have := Nat.pow_log_le_self 2 hn.ne'
  rw [pow_succ']
  exact_mod_cast Nat.mul_le_mul_left 2 this

section

variable {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {n J : ℕ} (hn : 0 < n)

include hc hc1 hn

theorem one_le_unionRate (j : ℕ) : 1 ≤ unionRate c n J j := by
  have hL : 0 ≤ Real.log (1 / c) := Real.log_nonneg (one_le_one_div hc hc1)
  unfold unionRate
  split_ifs
  · rw [le_div_iff₀ hc, one_mul]
    have h2 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ one_le_two
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    nlinarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have := one_le_startRate (ε := 1 / n) (by positivity)
      ((div_le_one (by positivity)).mpr hn1)
    linarith

/-- The failure probability of stage `j`, with `h` rows in which any label may stay. -/
theorem union_stage_fail {r h j : ℕ} (hr : 0 < r) (hh : h ≤ n) (hj : j < J) :
    2 ^ (n + h) * Real.exp (2 * n) * unionRate c n J j ^ (2 * n) *
      Real.exp (-(unionRate c n J j * ((n : ℝ) / 2 ^ (j + 1) * (c * r)) / r))
      ≤ (3 / 8) ^ (j + 2) := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have hk0 : 0 ≤ unionRate c n J j := by linarith [one_le_unionRate hc hc1 (J := J) hn j]
  set L := Real.log (1 / c) with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (one_le_one_div hc hc1)
  have hexp : Real.exp L = 1 / c := Real.exp_log (by positivity)
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  set z : ℝ := 4 * j + 12 + 4 * L with hz
  have hs : unionRate c n J j = 2 ^ (j + 1) * z / c := ite_eq_left hj
  have hk : unionRate c n J j ≤
      Real.exp ((j + 1 : ℕ) * Real.log 2 + (Real.log 12 + (z / 12 - 1)) + L) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_natCast_mul, Real.exp_log two_pos,
      Real.exp_log (by norm_num), hexp, hs]
    have := Real.add_one_le_exp (z / 12 - 1)
    calc 2 ^ (j + 1) * z / c = 2 ^ (j + 1) * (12 * (z / 12)) * (1 / c) := by ring
      _ ≤ _ := by gcongr; linarith
  have hbase : 4 * Real.exp 2 * unionRate c n J j ^ 2 * Real.exp (-z) ≤ (3 / 8) ^ (j + 2) := by
    calc _ ≤ Real.exp (Real.log 2) ^ 2 * Real.exp 2 *
          Real.exp ((j + 1 : ℕ) * Real.log 2 + (Real.log 12 + (z / 12 - 1)) + L) ^ 2 *
          Real.exp (-z) := by
          rw [Real.exp_log two_pos]; gcongr; norm_num
      _ = Real.exp (2 * Real.log 2 + 2 + 2 * ((j + 1 : ℕ) * Real.log 2 +
            (Real.log 12 + (z / 12 - 1)) + L) - z) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
            ← Real.exp_add]
          congr 1
      _ ≤ Real.exp ((j + 2 : ℕ) * -1) := by
          have h2 := Real.log_two_lt_d9
          have h3 := mul_le_mul_of_nonneg_left h2.le hj0
          gcongr
          push_cast
          linarith [log_twelve_lt]
      _ = Real.exp (-1) ^ (j + 2) := Real.exp_natCast_mul _ _
      _ ≤ _ := by gcongr; exact exp_neg_one_le.trans (by norm_num)
  have e1 : -(unionRate c n J j * ((n : ℝ) / 2 ^ (j + 1) * (c * r)) / r) = n * -z := by
    rw [hs]; field_simp
  have e2 : (2 : ℝ) ^ (n + h) ≤ 4 ^ n := by
    calc (2 : ℝ) ^ (n + h) ≤ 2 ^ (2 * n) := pow_le_pow_right₀ one_le_two (by omega)
      _ = _ := by rw [pow_mul]; norm_num
  calc _ ≤ 4 ^ n * Real.exp (2 * n) * unionRate c n J j ^ (2 * n) * Real.exp (n * -z) := by
        rw [e1]; gcongr
    _ = (4 * Real.exp 2 * unionRate c n J j ^ 2 * Real.exp (-z)) ^ n := by
        rw [mul_comm (2 : ℝ) (n : ℝ), Real.exp_natCast_mul, Real.exp_natCast_mul, pow_mul,
          ← mul_pow, ← mul_pow, ← mul_pow]
    _ ≤ ((3 / 8 : ℝ) ^ (j + 2)) ^ n := by gcongr
    _ ≤ _ := pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hn.ne'

/-- The mean weight of a label, up to the factor `1 / r`. -/
theorem sum_weight_unionRate (hJ : (n : ℝ) < 2 ^ J) :
    ∑ i : Fin (J + 1), (1 / 6 : ℝ) ^ (min (i : ℕ) J + 1) * unionRate c n J i
      ≤ (7 + 2 * Real.log (1 / c)) / c := by
  set L := Real.log (1 / c) with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (one_le_one_div hc hc1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Fin.sum_univ_eq_sum_range fun i ↦ (1 / 6 : ℝ) ^ (min i J + 1) * unionRate c n J i,
    sum_range_succ]
  have hgeo : ∀ m : ℕ, ∑ j ∈ range m, (1 / 6 : ℝ) ^ (j + 1) * (2 ^ (j + 1) * (4 * j + 12 + 4 * L))
      = 7 + 2 * L - (1 / 3) ^ m * (2 * m + 7 + 2 * L) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, ← mul_assoc, ← mul_pow, show (1 / 6 * 2 : ℝ) = 1 / 3 by norm_num]
      push_cast; ring
  have h1 : ∑ i ∈ range J, (1 / 6 : ℝ) ^ (min i J + 1) * unionRate c n J i
      = (7 + 2 * L - (1 / 3) ^ J * (2 * J + 7 + 2 * L)) / c := by
    rw [← hgeo, sum_div]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    rw [min_eq_left hi'.le, unionRate, ite_eq_left hi']
    ring
  have h2 : (1 / 6 : ℝ) ^ (min J J + 1) * unionRate c n J J ≤ (1 / 3) ^ J * (2 * J + 2) / c := by
    have hlog : Real.log n ≤ J := by
      have := Real.log_le_log hn0 hJ.le
      rw [Real.log_pow] at this
      nlinarith [Real.log_two_lt_d9, (J.cast_nonneg : (0 : ℝ) ≤ J)]
    have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    rw [min_self, unionRate, ite_eq_right (lt_irrefl J), startRate_one_div, le_div_iff₀ hc]
    calc _ ≤ (1 / 6 : ℝ) ^ (J + 1) * (12 * 2 ^ J * (1 + J)) * 1 := by gcongr
      _ = (1 / 6 * 2 : ℝ) ^ J * (2 * J + 2) := by rw [mul_pow, pow_succ]; ring
      _ = _ := by norm_num
  rw [h1]
  calc _ ≤ (7 + 2 * L - (1 / 3) ^ J * (2 * J + 7 + 2 * L)) / c + (1 / 3) ^ J * (2 * J + 2) / c :=
        add_le_add le_rfl h2
    _ = (7 + 2 * L - (1 / 3) ^ J * (5 + 2 * L)) / c := by ring
    _ ≤ _ := by
        gcongr
        have : 0 ≤ (1 / 3 : ℝ) ^ J * (5 + 2 * L) := by positivity
        linarith

/-- The mean number of marks of a label, up to the factor `1 / r`. -/
theorem sum_unionRate (hJ : (n : ℝ) < 2 ^ J) (hJ' : (2 : ℝ) ^ J ≤ 2 * n) :
    ∑ i : Fin (J + 1), unionRate c n J i
      ≤ 60 * n * (1 + Real.log n + Real.log (1 / c)) / c := by
  set L := Real.log (1 / c) with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (one_le_one_div hc hc1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [Fin.sum_univ_eq_sum_range fun i ↦ unionRate c n J i, sum_range_succ]
  have hgeo : ∀ m : ℕ, ∑ j ∈ range m, (2 : ℝ) ^ (j + 1) * (4 * j + 12 + 4 * L)
      ≤ 2 * 2 ^ m * (4 * m + 8 + 4 * L) := by
    intro m
    induction m with
    | zero => simp; positivity
    | succ m ih =>
      rw [sum_range_succ]
      have : (0 : ℝ) < 2 ^ m := by positivity
      push_cast
      rw [pow_succ (2 : ℝ) m]
      nlinarith
  have hJ1 : (1 : ℝ) ≤ J := by
    rcases Nat.eq_zero_or_pos J with rfl | h
    · rw [pow_zero] at hJ
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · exact_mod_cast h
  have hlog : (J - 1) * 0.6931471803 ≤ Real.log n := by
    have := Real.log_le_log (by positivity) hJ'
    rw [Real.log_pow, Real.log_mul two_ne_zero hn0.ne'] at this
    have h2 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sub_nonneg.mpr hJ1)
    linarith
  have h1 : ∑ i ∈ range J, unionRate c n J i ≤ 4 * n * (4 * J + 8 + 4 * L) / c := by
    calc _ = (∑ j ∈ range J, (2 : ℝ) ^ (j + 1) * (4 * j + 12 + 4 * L)) / c := by
          rw [sum_div]
          exact sum_congr rfl fun i hi ↦ by rw [unionRate, ite_eq_left (mem_range.mp hi)]
      _ ≤ 2 * (2 * n) * (4 * J + 8 + 4 * L) / c := by gcongr; exact (hgeo J).trans (by gcongr)
      _ = _ := by ring
  have h2 : unionRate c n J J ≤ 12 * n * (1 + Real.log n) / c := by
    rw [unionRate, ite_eq_right (lt_irrefl J), startRate_one_div, le_div_iff₀ hc]
    exact mul_le_of_le_one_right (by positivity) hc1
  calc _ ≤ 4 * n * (4 * J + 8 + 4 * L) / c + 12 * n * (1 + Real.log n) / c := add_le_add h1 h2
    _ = n * (16 * J + 44 + 16 * L + 12 * Real.log n) / c := by ring
    _ ≤ n * (60 * (1 + Real.log n + L)) / c := by gcongr; linarith
    _ = _ := by ring

end

end ShortRows
