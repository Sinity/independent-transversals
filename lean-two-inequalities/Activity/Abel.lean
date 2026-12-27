import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace NTAbel
noncomputable section

/-- Finite Abel identity with the last weight kept separate. -/
theorem by_parts (b D : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Icc m n, b j * D j =
      (∑ j ∈ Icc m n, b j) * D n +
      ∑ k ∈ Ico m n, (∑ j ∈ Icc m k, b j) * (D k - D (k+1)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [sum_Icc_succ_top (Nat.le_succ_of_le h), ih,
        sum_Icc_succ_top (Nat.le_succ_of_le h), sum_Ico_succ_top h]
    ring

/-- Only the final weight needs a sign. Empty intervals are allowed. -/
theorem decreasing_sum (b D : ℕ → ℝ) {m n : ℕ}
    (hs : ∀ k, m ≤ k → k ≤ n → ∑ j ∈ Icc m k, b j ≤ 0)
    (hd : ∀ k, m ≤ k → k < n → D (k+1) ≤ D k)
    (hn : 0 ≤ D n) : ∑ j ∈ Icc m n, b j * D j ≤ 0 := by
  by_cases h : m ≤ n
  · rw [by_parts b D h]
    refine add_nonpos (mul_nonpos_of_nonpos_of_nonneg (hs n h le_rfl) hn) ?_
    apply sum_nonpos
    intro k hk
    obtain ⟨hl, hu⟩ := mem_Ico.mp hk
    exact mul_nonpos_of_nonpos_of_nonneg (hs k hl hu.le) (sub_nonneg.mpr (hd k hl hu))
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge h)]

def v (r : ℝ) := 1 + r
def a (r : ℝ) := 1 / v r
def L (r : ℝ) := r * (1 + r) / (1 + 2*r)
def x (r : ℝ) := r / (1 + 2*r)

def D (q : ℕ) (r : ℝ) (c : ℕ → ℝ) (j : ℕ) :=
  c j / ((q.choose j : ℝ) * (L r / q)^j)

def term (q : ℕ) (r : ℝ) (j : ℕ) :=
  (q.choose j : ℝ) * (x r / q)^j * (r^j - v r * (-1)^j)

def F (q : ℕ) (r : ℝ) (c : ℕ → ℝ) (s : ℝ) :=
  ∑ j ∈ range (q+1), c j * (s - a r)^j

theorem L_pos {r : ℝ} (hr : 0 < r) : 0 < L r := by
  unfold L
  positivity

theorem rescale {q : ℕ} {r : ℝ} (hq : 1 ≤ q) (hr : 0 < r)
    (c : ℕ → ℝ) (j : ℕ) (hj : j ≤ q) :
    c j * (1 - a r)^j - v r * (c j * (0 - a r)^j) = term q r j * D q r c j := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : (0 : ℝ) < q.choose j := by exact_mod_cast Nat.choose_pos hj
  have hL := L_pos hr
  have hden : 0 < (q.choose j : ℝ) * (L r / q)^j := by positivity
  have h1 : (L r / q) * (1 - a r) = (x r / q) * r := by
    unfold L a v x
    field_simp
    ring
  have h0 : (L r / q) * (0 - a r) = (x r / q) * (-1) := by
    unfold L a v x
    field_simp
    ring
  unfold term D
  rw [← mul_div_assoc, eq_div_iff hden.ne']
  have e1 := congrArg (fun t : ℝ => t^j) h1
  have e0 := congrArg (fun t : ℝ => t^j) h0
  simp only [mul_pow] at e1 e0
  linear_combination (q.choose j : ℝ) * c j * e1 - (q.choose j : ℝ) * v r * c j * e0

theorem head_terms {q : ℕ} {r : ℝ} (hq : 1 ≤ q) (hr : 0 < r) (d : ℕ → ℝ) :
    ∑ j ∈ range 2, term q r j * d j = r * (d 1 - d 0) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hz : term q r 0 = -r := by simp [term, v]
  have ho : term q r 1 = r := by
    simp only [term, Nat.choose_one_right, pow_one, x, v]
    field_simp
    ring
  rw [sum_range_succ, sum_range_succ, sum_range_zero, hz, ho]
  ring

/-- Exact expansion, including the first two degrees. -/
theorem expansion {q : ℕ} {r : ℝ} (hq : 1 ≤ q) (hr : 0 < r) (c : ℕ → ℝ) :
    F q r c 1 - v r * F q r c 0 =
      r * (D q r c 1 - D q r c 0) + ∑ j ∈ Icc 2 q, term q r j * D q r c j := by
  unfold F
  rw [mul_sum, ← sum_sub_distrib, ← head_terms hq hr (D q r c),
      ← Ico_add_one_right_eq_Icc, sum_range_add_sum_Ico (fun j => term q r j * D q r c j)
        (show 2 ≤ q+1 from Nat.succ_le_succ hq)]
  apply sum_congr rfl
  intro j hj
  exact rescale hq hr c j (Nat.le_of_lt_succ (mem_range.mp hj))

/-- The gap estimate retains the loss from the first drop in normalized weight. -/
theorem gap {q : ℕ} {r : ℝ} {c : ℕ → ℝ} (hq : 1 ≤ q) (hr : 0 < r)
    (hs : ∀ k, 2 ≤ k → k ≤ q → ∑ j ∈ Icc 2 k, term q r j ≤ 0)
    (hd : ∀ j, 2 ≤ j → j < q → D q r c (j+1) ≤ D q r c j)
    (hn : 0 ≤ D q r c q) :
    F q r c 1 - v r * F q r c 0 ≤ r * (D q r c 1 - D q r c 0) := by
  rw [expansion hq hr]
  exact add_le_of_nonpos_right (decreasing_sum _ _ hs hd hn)

/-- The sign condition on prefixes and decreasing normalized coefficients imply mark removal. -/
theorem polynomial {q : ℕ} {r : ℝ} {c : ℕ → ℝ} (hq : 1 ≤ q) (hr : 0 < r)
    (hs : ∀ k, 2 ≤ k → k ≤ q → ∑ j ∈ Icc 2 k, term q r j ≤ 0)
    (hd : ∀ j, j < q → D q r c (j+1) ≤ D q r c j)
    (hn : 0 ≤ D q r c q) :
    F q r c 1 ≤ v r * F q r c 0 := by
  apply sub_nonpos.mp
  exact (gap hq hr hs (fun j _ => hd j) hn).trans
    (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr (hd 0 hq)))

/-- The cap-one boundary has no sign, positivity of the last weight,
or tail monotonicity requirement. -/
theorem cap_one {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ) :
    F 1 r c 1 - v r * F 1 r c 0 = r * (D 1 r c 1 - D 1 r c 0) := by
  rw [expansion le_rfl hr, Icc_eq_empty_of_lt (by decide : 1 < 2), sum_empty, add_zero]

/-- With nonnegative coefficients it suffices to provide the top sign on c. -/
theorem of_coeff {q : ℕ} {r : ℝ} {c : ℕ → ℝ} (hq : 1 ≤ q) (hr : 0 < r)
    (hs : ∀ k, 2 ≤ k → k ≤ q → ∑ j ∈ Icc 2 k, term q r j ≤ 0)
    (hd : ∀ j, j < q → D q r c (j+1) ≤ D q r c j)
    (hc : 0 ≤ c q) : F q r c 1 ≤ v r * F q r c 0 := by
  apply polynomial hq hr hs hd
  unfold D
  have := L_pos hr
  positivity

/-- At q=3 the last summand is positive. Both prefixes still have the
required sign, and equal normalized weights realize all descent hypotheses. -/
theorem cubic :
    let c := fun j : ℕ => ((3 : ℕ).choose j : ℝ) * (L 1 / 3)^j
    0 < term 3 1 3 ∧ F 3 1 c 1 ≤ v 1 * F 3 1 c 0 := by
  intro c
  have he : ∀ j, j ≤ 3 → D 3 1 c j = 1 := by
    intro j hj
    have hc : (0 : ℝ) < (3 : ℕ).choose j := by exact_mod_cast Nat.choose_pos hj
    have hl := L_pos (show (0 : ℝ) < 1 from one_pos)
    unfold D
    exact div_self (by positivity)
  constructor
  · norm_num [term, x, v, Nat.choose]
  apply polynomial (by decide) one_pos
  · intro k hk hk'
    have h : k = 2 ∨ k = 3 := by omega
    rcases h with rfl | rfl
    · norm_num [term, x, v, Nat.choose]
    · rw [sum_Icc_succ_top (show 2 ≤ 2+1 by decide)]
      norm_num [term, x, v, Nat.choose]
  · intro j hj
    rw [he _ hj, he _ hj.le]
  · rw [he 3 le_rfl]
    exact zero_le_one

end
end NTAbel
