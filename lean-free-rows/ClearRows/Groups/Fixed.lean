module

public import ClearRows.Systems.Matching
public import ClearRows.Groups.Columns
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One column with any number of ties

The label of one column `o` is fixed; each other column has at most two functions `p k j` that are
not zero. Then the mean of the product is a sum over matchings.

* `fixed_eq`: this sum.
* `value_eq_sum`: the mean over the labels of the column `o`.
-/

@[expose] public section

namespace ClearRows.Groups

open Finset Function

variable {J K V : Type*} [Fintype K] [DecidableEq K] [Fintype V] [DecidableEq V] [DecidableEq J]
  {Q : K → V → ℝ} {p : K → J → V → ℝ} {o : K}

/-- The distributions with the label `v` fixed in the column `o`. -/
def fixLaw (Q : K → V → ℝ) (o : K) (v : V) : K → V → ℝ := update Q o fun u ↦ if u = v then 1 else 0

omit [Fintype K] in
lemma sum_fixLaw (Q1 : ∀ k, ∑ v, Q k v = 1) (v : V) (k : K) : ∑ u, fixLaw Q o v k u = 1 := by
  rcases eq_or_ne k o with rfl | hk
  · simp [fixLaw]
  · simpa [fixLaw, hk] using Q1 k

omit [Fintype K] [DecidableEq J] in
lemma avg_fixLaw_self (v : V) (j : J) : avg (fixLaw Q o v) p o j = p o j v := by simp [avg, fixLaw]

omit [Fintype K] [DecidableEq J] in
lemma avg_fixLaw {k : K} (hk : k ≠ o) (v : V) (j : J) : avg (fixLaw Q o v) p k j = avg Q p k j := by
  simp [avg, fixLaw, hk]

omit [Fintype K] [DecidableEq J] in
lemma cov_fixLaw_self (v : V) (i j : J) : cov (fixLaw Q o v) p o i j = 0 := by
  rw [cov, avg_fixLaw_self, avg_fixLaw_self]
  simp [fixLaw]

omit [Fintype K] [DecidableEq J] in
lemma cov_fixLaw {k : K} (hk : k ≠ o) (v : V) (i j : J) :
    cov (fixLaw Q o v) p k i j = cov Q p k i j := by
  rw [cov, avg_fixLaw hk, avg_fixLaw hk, cov]
  simp [fixLaw, hk]

omit [DecidableEq J] in
/-- The mean is the mean over the label of the column `o`. -/
lemma value_eq_sum (s : Finset J) :
    value Q p s = ∑ v, Q o v * value (fixLaw Q o v) p s := by
  have h (y : K → V) : prob Q y = ∑ v, Q o v * prob (fixLaw Q o v) y := by
    have e (v : V) : prob (fixLaw Q o v) y =
        (if y o = v then 1 else 0) * ∏ k ∈ univ.erase o, Q k (y k) := by
      rw [prob, ← mul_prod_erase univ _ (mem_univ o)]
      congr 1
      · simp [fixLaw]
      · exact prod_congr rfl fun k hk ↦ by simp [fixLaw, ne_of_mem_erase hk]
    simp only [e, ← mul_assoc, ← sum_mul, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
      ite_true]
    rw [prob, mul_prod_erase univ (fun k ↦ Q k (y k)) (mem_univ o)]
  simp only [value, mean, h, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

/-- **The sum over matchings**, if the label of the column `o` is fixed. -/
theorem fixed_eq (Q1 : ∀ k, ∑ v, Q k v = 1) (v : V)
    (two : ∀ k ≠ o, ∀ i j l, i ≠ j → i ≠ l → j ≠ l → p k i = 0 ∨ p k j = 0 ∨ p k l = 0)
    (s : Finset J) :
    4 ^ #s * value (fixLaw Q o v) p s = val (fun j ↦ 2 - 4 * rest (fixLaw Q o v) p j)
      (fun i j ↦ -(16 * ∑ k, cov (fixLaw Q o v) p k i j)) s := by
  have F1 := sum_fixLaw (o := o) Q1 v
  have symm (i j : J) : -(16 * ∑ k, cov (fixLaw Q o v) p k i j) =
      -(16 * ∑ k, cov (fixLaw Q o v) p k j i) := by
    simp only [cov, mul_comm (p _ i _), mul_comm (avg _ p _ i)]
  -- The column with the fixed label.
  have column (t : Finset J) (i : J) : mean (fixLaw Q o v) (fun y ↦
      (p o i (y o) - avg (fixLaw Q o v) p o i) * ∏ j ∈ t, free p j y) =
        -∑ j ∈ t, cov (fixLaw Q o v) p o i j * value (fixLaw Q o v) p (t.erase j) := by
    simp only [cov_fixLaw_self, zero_mul, sum_const_zero, neg_zero]
    refine sum_eq_zero fun y _ ↦ ?_
    rcases eq_or_ne (y o) v with hy | hy
    · simp [avg_fixLaw_self, hy]
    · have : fixLaw Q o v o (y o) = 0 := by simp [fixLaw, hy]
      rw [prob, prod_eq_zero (mem_univ o) this, zero_mul]
  have recursion {t : Finset J} {i : J} (hi : i ∉ t) : value (fixLaw Q o v) p (insert i t) =
      rest (fixLaw Q o v) p i * value (fixLaw Q o v) p t +
        ∑ j ∈ t, (∑ k, cov (fixLaw Q o v) p k i j) * value (fixLaw Q o v) p (t.erase j) := by
    have e (y : K → V) : ∏ j ∈ insert i t, free p j y =
        rest (fixLaw Q o v) p i * ∏ j ∈ t, free p j y -
          ∑ k, (p k i (y k) - avg (fixLaw Q o v) p k i) * ∏ j ∈ t, free p j y := by
      rw [prod_insert hi, ← sum_mul, sum_sub_distrib, free, rest]
      ring
    have h : mean (fixLaw Q o v) (fun y ↦ rest (fixLaw Q o v) p i * ∏ j ∈ t, free p j y) =
        rest (fixLaw Q o v) p i * value (fixLaw Q o v) p t := by
      simp only [value, mean, mul_sum, mul_left_comm]
    have c (k : K) : mean (fixLaw Q o v) (fun y ↦
        (p k i (y k) - avg (fixLaw Q o v) p k i) * ∏ j ∈ t, free p j y) =
          -∑ j ∈ t, cov (fixLaw Q o v) p k i j * value (fixLaw Q o v) p (t.erase j) := by
      rcases eq_or_ne k o with rfl | hk
      · exact column t i
      · exact mean_column F1 fun j hj l hl hjl ↦ two k hk i j l (ne_of_mem_of_not_mem hj hi).symm
          (ne_of_mem_of_not_mem hl hi).symm hjl
    rw [value]
    simp only [e, mean_sub, mean_sum, h, c, sum_neg_distrib, sub_neg_eq_add, sum_mul]
    rw [sum_comm]
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp [value_empty F1, val_empty]
    have lt := card_erase_lt_of_mem hi
    have c1 := card_erase_add_one hi
    have h1 := recursion (notMem_erase i s)
    rw [insert_erase hi] at h1
    rw [h1, val_eq symm hi, expand, ← ih _ lt _ rfl, ← c1, pow_succ, mul_add,
      mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · ring
    · refine sum_congr rfl fun j hj ↦ ?_
      rw [← ih _ (card_erase_le.trans_lt lt) _ rfl, ← card_erase_add_one hj, pow_succ]
      ring

end ClearRows.Groups
