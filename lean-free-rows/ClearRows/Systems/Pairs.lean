module

public import ClearRows.Systems.Conflicts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The conflicts of single pairs of rows

`dev i j` is the part of the number of conflicts that belongs to the rows `i` and `j` alone.

* `pair_formula`: the second moment of `dev i j`.
* `sum_mean_dev_mul_dev`: different pairs are uncorrelated.
-/

@[expose] public section

namespace ClearRows

open Finset Function

variable {I V : Type*} [DecidableEq I] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (w : I → V → ℝ)

/-- The probability of a conflict between the rows `i` and `j`. -/
def meet (i j : I) : ℝ := ∑ u, w i u * load G w i j u

/-- The part of the number of conflicts that belongs to the rows `i` and `j` alone. -/
def dev (i j : I) (u v : V) : ℝ := conf G u v - load G w i j u - load G w j i v + meet G w i j

variable {G w}

lemma meet_symm (i j : I) : meet G w i j = meet G w j i := by
  by_cases h : i = j
  · rw [h]
  simp only [meet, load, rowLoad, h, Ne.symm h, ite_false, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ ?_
  rw [conf_symm u v]
  ring

lemma dev_symm (i j : I) (u v : V) : dev G w i j u v = dev G w j i v u := by
  rw [dev, dev, conf_symm u v, meet_symm i j]
  ring

lemma dev_self (i : I) (u : V) : dev G w i i u u = 0 := by simp [dev, conf, load, meet]

/-- The mean over the label of row `i` alone is zero. -/
lemma sum_dev (w1 : ∀ i, ∑ u, w i u = 1) {i j : I} (h : i ≠ j) (v : V) :
    ∑ u, w i u * dev G w i j u v = 0 := by
  have h1 : ∑ u, w i u * conf G u v = load G w j i v := by simp [load, rowLoad, h.symm, conf_symm v]
  simp only [dev, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, w1, h1]
  simp [meet]

/-- **The formula for one pair of rows.** -/
theorem pair_formula (w1 : ∀ i, ∑ u, w i u = 1) {i j : I} (h : i ≠ j) :
    ∑ u, ∑ v, w i u * w j v * dev G w i j u v ^ 2 - meet G w i j / 4 =
      ∑ u, ∑ v, w i u * w j v *
        (conf G u v * (2 * (1 / 2 - load G w i j u) * (1 / 2 - load G w j i v) + 1 / 4 -
            load G w i j u * load G w j i v) +
          (1 - conf G u v) * (load G w i j u * load G w j i v)) := by
  set r := load G w i j with hr
  set s := load G w j i with hs
  set q := meet G w i j with hq
  have hr' (u : V) : ∑ v, w j v * conf G u v = r u := by simp [hr, load, rowLoad, h]
  have hs' (v : V) : ∑ u, w i u * conf G u v = s v := by
    simp [hs, load, rowLoad, h.symm, conf_symm v]
  have qr : ∑ u, w i u * r u = q := rfl
  have qs : ∑ v, w j v * s v = q := (meet_symm i j).symm
  -- Means of a function of `u` times a function of `v`, and of a conflict times either.
  have prod (a b : V → ℝ) : ∑ u, ∑ v, w i u * w j v * (a u * b v) =
      (∑ u, w i u * a u) * ∑ v, w j v * b v := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by ring
  have left (a : V → ℝ) : ∑ u, ∑ v, w i u * w j v * (a u * conf G u v) =
      ∑ u, w i u * (a u * r u) := by
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← hr', mul_sum, mul_sum]
    exact sum_congr rfl fun v _ ↦ by ring
  have right (b : V → ℝ) : ∑ u, ∑ v, w i u * w j v * (b v * conf G u v) =
      ∑ v, w j v * (b v * s v) := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [← hs', mul_sum, mul_sum]
    exact sum_congr rfl fun u _ ↦ by ring
  have e1 := prod (fun u ↦ r u * r u) fun _ ↦ 1
  have e2 := prod (fun _ ↦ 1) fun v ↦ s v * s v
  have e3 := prod r s
  have e4 := prod r fun _ ↦ 1
  have e5 := prod (fun _ ↦ 1) s
  have e7 := left r
  have e8 := right s
  have e9 := left fun _ ↦ 1
  simp only [mul_one, one_mul, w1, qr, qs] at e1 e2 e3 e4 e5 e7 e8 e9
  have key (u v : V) : w i u * w j v * dev G w i j u v ^ 2 =
      w i u * w j v * (conf G u v * (2 * (1 / 2 - r u) * (1 / 2 - s v) + 1 / 4 - r u * s v) +
        (1 - conf G u v) * (r u * s v)) +
      (w i u * w j v * (r u * r u) - w i u * w j v * (r u * conf G u v) +
        (w i u * w j v * (s v * s v) - w i u * w j v * (s v * conf G u v)) +
        w i u * w j v * (r u * s v) + 2 * q * (w i u * w j v * conf G u v) + q ^ 2 * (w i u * w j v)
        + 1 / 4 * (w i u * w j v * conf G u v) - 2 * q * (w i u * w j v * r u) -
        2 * q * (w i u * w j v * s v)) := by
    have hc : conf G u v ^ 2 = conf G u v := by unfold conf; split_ifs <;> norm_num
    rw [dev, ← hr, ← hs, ← hq]
    linear_combination w i u * w j v * hc
  simp only [key, sum_add_distrib, sum_sub_distrib, ← mul_sum, e1, e2, e3, e4, e5, e7, e8, e9,
    w1, mul_one]
  ring

variable [Fintype I]

/-- Terms of different pairs are uncorrelated: one row occurs in the first pair only. -/
lemma mean_dev_mul_dev_of_ne (w1 : ∀ i, ∑ u, w i u = 1) {i j k l : I} (hj : i ≠ j) (hk : i ≠ k)
    (hl : i ≠ l) : mean w (fun x ↦ dev G w i j (x i) (x j) * dev G w k l (x k) (x l)) = 0 := by
  rw [mean_update w1 i]
  simp only [update_self, update_of_ne hj.symm, update_of_ne hk.symm, update_of_ne hl.symm,
    ← mul_assoc, ← sum_mul, sum_dev w1 hj, zero_mul]
  simp [mean]

lemma sum_mean_dev_mul_dev (w1 : ∀ i, ∑ u, w i u = 1) (i j : I) :
    ∑ k, ∑ l, mean w (fun x ↦ dev G w i j (x i) (x j) * dev G w k l (x k) (x l)) =
      2 * mean w fun x ↦ dev G w i j (x i) (x j) ^ 2 := by
  by_cases h : i = j
  · subst h
    simp [dev_self, mean]
  rw [← Fintype.sum_prod_type', Fintype.sum_eq_add (i, j) (j, i) (by simp [h])]
  · simp only [dev_symm j i, ← sq, two_mul]
  · rintro ⟨k, l⟩ ⟨h1, h2⟩
    dsimp only
    by_cases hkl : k = l
    · subst hkl
      simp [dev_self, mean]
    by_cases hi : i ≠ k ∧ i ≠ l
    · exact mean_dev_mul_dev_of_ne w1 h hi.1 hi.2
    · simp only [dev_symm i j]
      refine mean_dev_mul_dev_of_ne w1 (Ne.symm h) ?_ ?_ <;> rintro rfl <;> simp_all

end ClearRows
