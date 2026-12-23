module

public import ClearRows.Blocked.Bound
public import ClearRows.Groups.Fixed
public import ClearRows.Groups.Main
public import ClearRows.Groups.Raise
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bound with one column with any number of ties

* `le_value_of_one`: at least four simple rows, and all columns except one have at most two ties.
* `two_div_le_except_one`: the bound for the rows, for any number of simple rows.
-/

@[expose] public section

namespace ClearRows.Groups

open Finset

variable {J K V : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype V]
  [DecidableEq V] {Q : K → V → ℝ} {p : K → J → V → ℝ} {w : K → J → ℝ} {o : K}

/-- The bound for a fixed label of the column `o`. -/
lemma le_value_fixLaw (h : Columns Q p w)
    (two : ∀ k ≠ o, ∀ i j l, i ≠ j → i ≠ l → j ≠ l → p k i = 0 ∨ p k j = 0 ∨ p k l = 0)
    (four : 4 ≤ Fintype.card J) (v : V) :
    2 + ∑ j, (2 * w o j - 4 * p o j v) ≤ 4 ^ Fintype.card J * value (fixLaw Q o v) p univ := by
  classical
  have w0 := h.weight_nonneg
  have pw (j : J) := h.le_weight o j v
  have p0 (j : J) := h.nonneg o j v
  -- The weight of the labels of row `i` in the other columns with ties to `i` and `j`.
  let W (i j : J) : ℝ := ∑ k ∈ univ.erase o, if p k i = 0 ∨ p k j = 0 then 0 else w k i
  let a (i j : J) : ℝ := min (W i j * W j i) (min (W i j / 2) (W j i / 2))
  let D (j : J) : ℝ := max 0 (4 * p o j v - 2 * w o j)
  have W0 (i j : J) : 0 ≤ W i j := sum_nonneg fun k _ ↦ by split_ifs; exacts [le_rfl, w0 k i]
  have D0 (j : J) : 0 ≤ D j := le_max_left _ _
  have D1 (j : J) : D j ≤ 2 * p o j v :=
    max_le (by linarith [p0 j]) (by linarith [pw j])
  have others (j : J) : ∑ k ∈ univ.erase o, w k j ≤ 1 - w o j := by
    have := h.sum_weight j
    rw [← add_sum_erase _ _ (mem_univ o)] at this
    linarith
  have sumW (i : J) : ∑ j ∈ univ.erase i, W i j ≤ 1 - w o i := by
    refine le_trans ?_ (others i)
    rw [sum_comm]
    refine sum_le_sum fun k hk ↦ ?_
    by_cases hj : ∃ j ∈ univ.erase i, ¬ (p k i = 0 ∨ p k j = 0)
    · obtain ⟨j, hj, hkj⟩ := hj
      rw [sum_eq_single_of_mem j hj fun l hl hlj ↦ ite_eq_left ?_, ite_eq_right hkj]
      rcases two k (ne_of_mem_erase hk) i j l (ne_of_mem_erase hj).symm (ne_of_mem_erase hl).symm
        hlj.symm with h | h | h
      exacts [.inl h, absurd (.inr h) hkj, .inr h]
    · rw [sum_eq_zero fun j hj' ↦ ite_eq_left (not_not.mp fun h' ↦ hj ⟨j, hj', h'⟩)]
      exact w0 k i
  have sys : System D (fun i j ↦ 2 * W i j) (fun i j ↦ 4 * a i j) univ := by
    refine ⟨fun i j ↦ ?_, fun j _ ↦ D0 j, fun i _ j _ _ ↦ by linarith [W0 i j],
      fun i _ j _ _ ↦ ?_, fun i _ j _ _ ↦ ?_, fun i _ j _ _ ↦ ?_, fun i _ ↦ ?_⟩
    · simp only [a, mul_comm (W i j), min_comm (W i j / 2)]
    · have h1 := W0 i j
      have h2 := W0 j i
      exact mul_nonneg (by norm_num)
        (le_min (mul_nonneg h1 h2) (le_min (by linarith) (by linarith)))
    · have : a i j ≤ W i j * W j i := min_le_left _ _
      linarith
    · have : a i j ≤ W i j / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · rw [← mul_sum]
      linarith [sumW i, D1 i, pw i]
  have cov_le (i j : J) : -(4 * ∑ k, cov (fixLaw Q o v) p k i j) ≤ a i j := by
    let x (i j : J) (k : K) : ℝ := if p k i = 0 ∨ p k j = 0 then 0 else min (w k i) (1 / 2)
    have x0 (i j : J) (k : K) : 0 ≤ x i j k := by
      simp only [x]
      split_ifs
      exacts [le_rfl, le_min (w0 k i) (by norm_num)]
    have x1 (i j : J) (k : K) : x i j k ≤ 1 / 2 := by
      simp only [x]
      split_ifs
      exacts [by norm_num, min_le_right _ _]
    have xW (i j : J) : ∑ k ∈ univ.erase o, x i j k ≤ W i j := sum_le_sum fun k _ ↦ by
      simp only [x]
      split_ifs
      exacts [le_rfl, min_le_left _ _]
    have h1 : -(4 * ∑ k, cov (fixLaw Q o v) p k i j) ≤ ∑ k ∈ univ.erase o, x i j k * x j i k := by
      rw [← add_sum_erase _ _ (mem_univ o), cov_fixLaw_self, zero_add, mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun k hk ↦ ?_
      rw [cov_fixLaw (ne_of_mem_erase hk)]
      by_cases hk : p k i = 0 ∨ p k j = 0
      · have : cov Q p k i j = 0 := by rcases hk with h | h <;> simp [cov, avg, h]
        rw [this]
        simpa using mul_nonneg (x0 i j k) (x0 j i k)
      · simp only [x, ite_eq_right hk, ite_eq_right (or_comm.not.mp hk)]
        exact h.neg_cov_le k i j
    refine h1.trans (le_min ?_ (le_min ?_ ?_))
    · refine le_trans ?_ (mul_le_mul (xW i j) (xW j i) (sum_nonneg fun k _ ↦ x0 j i k) (W0 i j))
      rw [sum_mul]
      exact sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (single_le_sum (fun k _ ↦ x0 j i k) hk) (x0 i j k)
    · refine le_trans (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (x1 j i k) (x0 i j k)) ?_
      rw [← sum_mul]
      linarith [xW i j]
    · refine le_trans (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (x1 i j k) (x0 j i k)) ?_
      rw [← mul_sum]
      linarith [xW j i]
  have rest_le (j : J) : 2 - 4 * rest (fixLaw Q o v) p j ≤ 4 * p o j v - 2 * w o j := by
    have h1 : ∑ k ∈ univ.erase o, avg (fixLaw Q o v) p k j ≤ ∑ k ∈ univ.erase o, w k j / 2 :=
      sum_le_sum fun k hk ↦ (avg_fixLaw (ne_of_mem_erase hk) v j).trans_le (h.avg_le k j)
    rw [← sum_div] at h1
    rw [rest, ← add_sum_erase _ _ (mem_univ o), avg_fixLaw_self]
    linarith [others j]
  have sumD : ∑ j, D j ≤ 1 := by
    have := sum_le_sum fun j (_ : j ∈ univ) ↦ D1 j
    rw [← mul_sum] at this
    linarith [h.half o v]
  -- The bound for all rows, and for all rows except one.
  have b1 := Blocked.bound (Fintype.card J) (by omega) (by omega) D _ _ univ sys card_univ
    (by linarith)
  have b2 (i : J) : 1 ≤ val D (fun i j ↦ 4 * a i j) (univ.erase i) := by
    have h1 := card_erase_of_mem (mem_univ i)
    rw [card_univ] at h1
    have h2 : ∑ j ∈ univ.erase i, D j ≤ ∑ j, D j :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ ↦ D0 j
    have := Blocked.bound (Fintype.card J - 1) (by omega) (by omega) D _ _ _
      (sys.mono (erase_subset i univ)) h1 (by linarith)
    linarith
  have h1 := val_add_le (d := fun j ↦ 2 - 4 * rest (fixLaw Q o v) p j)
    (l := fun i j ↦ -(16 * ∑ k, cov (fixLaw Q o v) p k i j)) sys
    (fun i j ↦ by simp only [cov, mul_comm (p _ i _), mul_comm (avg _ p _ i)])
    (fun j _ ↦ (rest_le j).trans (le_max_right _ _))
    fun i _ j _ _ ↦ by linarith [cov_le i j]
  rw [← fixed_eq h.sum_prob v two, card_univ] at h1
  have h2 : ∑ j, (D j + (2 * w o j - 4 * p o j v)) ≤
      ∑ j, (D j - (2 - 4 * rest (fixLaw Q o v) p j)) *
        val D (fun i j ↦ 4 * a i j) (univ.erase j) := by
    refine sum_le_sum fun j _ ↦ ?_
    have h3 : 4 * p o j v - 2 * w o j ≤ D j := le_max_right _ _
    have h4 := rest_le j
    exact (by linarith : _ ≤ D j - (2 - 4 * rest (fixLaw Q o v) p j)).trans
      (le_mul_of_one_le_right (by linarith) (b2 j))
  rw [sum_add_distrib] at h2
  linarith

/-- **One column with any number of ties.** -/
theorem le_value_of_one (h : Columns Q p w)
    (two : ∀ k ≠ o, ∀ i j l, i ≠ j → i ≠ l → j ≠ l → p k i = 0 ∨ p k j = 0 ∨ p k l = 0)
    (four : 4 ≤ Fintype.card J) : 2 / 4 ^ Fintype.card J ≤ value Q p univ := by
  have h1 : ∑ v, Q o v * (2 + ∑ j, (2 * w o j - 4 * p o j v)) ≤
      ∑ v, Q o v * (4 ^ Fintype.card J * value (fixLaw Q o v) p univ) :=
    sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (le_value_fixLaw h two four v)
      (h.prob_nonneg o v)
  have h2 : ∑ v, Q o v * (2 + ∑ j, (2 * w o j - 4 * p o j v)) =
      2 + ∑ j, (2 * w o j - 4 * avg Q p o j) := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, h.sum_prob, one_mul, mul_sum]
    rw [sum_comm]
    refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.sum_prob, one_mul, avg, mul_sum]
    exact congrArg _ (sum_congr rfl fun v _ ↦ by ring)
  have h3 : 0 ≤ ∑ j, (2 * w o j - 4 * avg Q p o j) :=
    sum_nonneg fun j _ ↦ by linarith [h.avg_le o j]
  have h4 : ∑ v, Q o v * (4 ^ Fintype.card J * value (fixLaw Q o v) p univ) =
      4 ^ Fintype.card J * value Q p univ := by
    rw [value_eq_sum (o := o), mul_sum]
    exact sum_congr rfl fun v _ ↦ by ring
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Theorem 6.4.** Each arbitrary row, except possibly the row `o`, has conflicts with at most two
of the simple rows. -/
theorem two_div_le_except_one {G : SimpleGraph V} [DecidableRel G.Adj] {P : J ⊕ K → V → ℝ}
    (h : Rows G P) [Nonempty J] (o : K) (two : ∀ k ≠ o,
      {j | ∃ u v, P (.inl j) u ≠ 0 ∧ P (.inr k) v ≠ 0 ∧ G.Adj u v}.ncard ≤ 2) :
    2 / 4 ^ Fintype.card J ≤
      ∑ x : J ⊕ K → V with ∀ i j, ¬ G.Adj (x i) (x j), ∏ i, P i (x i) := by
  rcases le_or_gt (Fintype.card J) 3 with three | four
  · exact two_div_le_of_card_le h three
  rw [prob_eq h]
  exact le_value_of_one (o := o) (columns h) (fun k hk ↦ loadIn_eq_zero_of_two (two k hk)) four

end ClearRows.Groups
