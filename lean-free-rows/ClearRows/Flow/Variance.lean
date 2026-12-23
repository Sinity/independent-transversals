module

public import ClearRows.Flow.System
public import ClearRows.Systems.Pairs
import Mathlib.Algebra.BigOperators.Field

/-!
# The variance of the number of conflicts

Every label of row `i` has conflict load exactly `1 / 2` with the other rows. The number `h` of
conflicts, minus its mean, is a sum over the pairs of rows of the terms `dev i j`, and different
pairs are uncorrelated. For one pair the second moment of `dev` is at least a quarter of the
probability `meet i j` of a conflict.

* `variance_eq`: the variance is half the sum of the second moments over the ordered pairs.
* `le_variance`: the variance of `h` is at least `n / 16`.
-/

@[expose] public section

namespace ClearRows.Flow

open Finset Function

variable {I V : Type*} [DecidableEq I] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {w : I → V → ℝ}

/-- For one pair, the second moment is at least a quarter of the probability of a conflict. -/
lemma meet_le (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1) {i j : I} (h : i ≠ j)
    (hi : ∀ u, w i u ≠ 0 → load G w i j u ≤ 1 / 2)
    (hj : ∀ v, w j v ≠ 0 → load G w j i v ≤ 1 / 2) :
    meet G w i j / 4 ≤ ∑ u, ∑ v, w i u * w j v * dev G w i j u v ^ 2 := by
  rw [← sub_nonneg, pair_formula w1 h]
  refine sum_nonneg fun u _ ↦ sum_nonneg fun v _ ↦ ?_
  by_cases hu : w i u = 0
  · simp [hu]
  by_cases hv : w j v = 0
  · simp [hv]
  have r0 := load_nonneg (G := G) w0 i j u
  have s0 := load_nonneg (G := G) w0 j i v
  have r1 := hi u hu
  have s1 := hj v hv
  refine mul_nonneg (mul_nonneg (w0 i u) (w0 j v)) ?_
  unfold conf
  split_ifs
  · nlinarith [mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr s1),
      mul_le_mul r1 s1 s0 (by norm_num)]
  · simpa using mul_nonneg r0 s0

variable [Fintype I]

variable (G) in
/-- The variance of the number of conflicts. -/
noncomputable def variance (w : I → V → ℝ) : ℝ :=
  (mean w fun x ↦ (conflicts G x : ℝ) ^ 2) - (mean w fun x ↦ (conflicts G x : ℝ)) ^ 2

section Half

variable (w1 : ∀ i, ∑ u, w i u = 1) (half : ∀ i u, w i u ≠ 0 → ∑ j, load G w i j u = 1 / 2)

include w1 half

lemma sum_meet : ∑ i, ∑ j, meet G w i j = Fintype.card I / 2 := by
  have h (i : I) : ∑ j, meet G w i j = 1 / 2 := by
    have h1 : ∑ u, w i u * (1 / 2) = 1 / 2 := by rw [← sum_mul, w1, one_mul]
    simp only [meet]
    rw [sum_comm, ← h1]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [← mul_sum]
    by_cases hu : w i u = 0
    · simp [hu]
    · rw [half i u hu]
  simp [h, div_eq_mul_inv]

lemma sum_dev_eq {x : I → V} (hx : prob w x ≠ 0) :
    ∑ i, ∑ j, dev G w i j (x i) (x j) = 2 * conflicts G x - Fintype.card I / 2 := by
  have h1 (i : I) : ∑ j, load G w i j (x i) = 1 / 2 :=
    half i _ (prod_ne_zero_iff.mp hx i (mem_univ i))
  have h2 : ∑ i, ∑ j, load G w j i (x j) = Fintype.card I / 2 := by
    rw [sum_comm]
    simp [h1, div_eq_mul_inv]
  simp only [dev, sum_add_distrib, sum_sub_distrib, h1, h2, sum_meet w1 half, two_mul_conflicts]
  simp [div_eq_mul_inv]

lemma mean_conflicts : mean w (fun x ↦ (conflicts G x : ℝ)) = Fintype.card I / 4 := by
  have h : mean w (fun x ↦ ∑ i, ∑ j, dev G w i j (x i) (x j)) = 0 := by
    simp only [mean_sum]
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [dev_self, mean]
    · rw [mean_update w1 i]
      simp [update_of_ne (Ne.symm hij), sum_dev w1 hij, mean]
  have h1 : mean w (fun x ↦ ∑ i, ∑ j, dev G w i j (x i) (x j)) =
      2 * mean w (fun x ↦ (conflicts G x : ℝ)) - Fintype.card I / 2 * ∑ x, prob w x := by
    simp only [mean]
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : prob w x = 0
    · simp [hx]
    · rw [sum_dev_eq w1 half hx]
      ring
  rw [h, sum_prob w1] at h1
  linarith

/-- The variance is half the sum of the second moments over the ordered pairs of rows. -/
theorem variance_eq : variance G w =
    (∑ i, ∑ j, mean w fun x ↦ dev G w i j (x i) (x j) ^ 2) / 2 := by
  have h1 : mean w (fun x ↦ (∑ i, ∑ j, dev G w i j (x i) (x j)) ^ 2) =
      2 * ∑ i, ∑ j, mean w fun x ↦ dev G w i j (x i) (x j) ^ 2 := by
    have h (x : I → V) : (∑ i, ∑ j, dev G w i j (x i) (x j)) ^ 2 =
        ∑ i, ∑ j, ∑ k, ∑ l, dev G w i j (x i) (x j) * dev G w k l (x k) (x l) := by
      rw [sq, sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_mul]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ mul_sum ..
    simp only [h, mean_sum, sum_mean_dev_mul_dev w1, mul_sum]
  have h2 : mean w (fun x ↦ (∑ i, ∑ j, dev G w i j (x i) (x j)) ^ 2) =
      4 * mean w (fun x ↦ (conflicts G x : ℝ) ^ 2) -
        2 * Fintype.card I * mean w (fun x ↦ (conflicts G x : ℝ)) +
          Fintype.card I ^ 2 / 4 * ∑ x, prob w x := by
    simp only [mean]
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : prob w x = 0
    · simp [hx]
    · rw [sum_dev_eq w1 half hx]
      ring
  rw [sum_prob w1, mean_conflicts w1 half] at h2
  rw [variance, mean_conflicts w1 half]
  linarith

/-- **The variance.** The variance of the number of conflicts is at least `n / 16`. -/
theorem le_variance (w0 : ∀ i u, 0 ≤ w i u) : Fintype.card I / 16 ≤ variance G w := by
  have le (i j : I) (u : V) (hu : w i u ≠ 0) : load G w i j u ≤ 1 / 2 :=
    (single_le_sum (f := fun j ↦ load G w i j u) (fun j _ ↦ load_nonneg w0 i j u)
      (mem_univ j)).trans_eq (half i u hu)
  have h : ∑ i, ∑ j, meet G w i j / 4 ≤
      ∑ i, ∑ j, mean w fun x ↦ dev G w i j (x i) (x j) ^ 2 := by
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp [dev_self, mean, meet, load]
    · rw [mean_pair w1 hij fun u v ↦ dev G w i j u v ^ 2]
      exact meet_le w0 w1 hij (le i j) (le j i)
  simp only [← sum_div, sum_meet w1 half] at h
  rw [variance_eq w1 half]
  linarith

end Half

end ClearRows.Flow
