module

public import ClearRows.Systems.Pairs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The second moment of the number of conflicts

Let `Z` be twice the number of conflicts in a choice.

* `le_mean_sq`: the bound for the mean of `(n - Z) * (n - Z - 1)`.
-/

@[expose] public section

namespace ClearRows.Pairs

open Finset Function

variable {I V : Type*} [DecidableEq I] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {w : I → V → ℝ}

/-- A lower bound for the second moment of one pair. -/
lemma le_sum_dev_sq (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1) {i j : I} (h : i ≠ j)
    (hi : ∀ u, w i u ≠ 0 → load G w i j u ≤ 1 / 2)
    (hj : ∀ v, w j v ≠ 0 → load G w j i v ≤ 1 / 2) :
    meet G w i j / 4 + (∑ u, w i u * (load G w i j u * (1 / 2 - load G w i j u)) +
        ∑ v, w j v * (load G w j i v * (1 / 2 - load G w j i v))) / 2 ≤
      ∑ u, ∑ v, w i u * w j v * dev G w i j u v ^ 2 := by
  have e1 : ∑ u, w i u * (load G w i j u * (1 / 2 - load G w i j u)) =
      ∑ u, ∑ v, w i u * w j v * (conf G u v * (1 / 2 - load G w i j u)) := by
    refine sum_congr rfl fun u _ ↦ ?_
    have e : load G w i j u = ∑ v, w j v * conf G u v := by simp [load, rowLoad, h]
    nth_rw 1 [e]
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun v _ ↦ by ring
  have e2 : ∑ v, w j v * (load G w j i v * (1 / 2 - load G w j i v)) =
      ∑ u, ∑ v, w i u * w j v * (conf G u v * (1 / 2 - load G w j i v)) := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    have e : load G w j i v = ∑ u, w i u * conf G u v := by
      simp [load, rowLoad, h.symm, conf_symm v]
    nth_rw 1 [e]
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun u _ ↦ by ring
  rw [e1, e2, ← sum_add_distrib, sum_div, ← le_sub_iff_add_le', pair_formula w1 h]
  refine sum_le_sum fun u _ ↦ ?_
  rw [← sum_add_distrib, sum_div]
  refine sum_le_sum fun v _ ↦ ?_
  by_cases hu : w i u = 0
  · simp [hu]
  by_cases hv : w j v = 0
  · simp [hv]
  have r0 := load_nonneg (G := G) w0 i j u
  have s0 := load_nonneg (G := G) w0 j i v
  have r1 := hi u hu
  have s1 := hj v hv
  rw [← mul_add, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (w0 i u) (w0 j v))
  unfold conf
  split_ifs
  · nlinarith [mul_nonneg r0 (sub_nonneg.mpr s1), mul_nonneg s0 (sub_nonneg.mpr r1)]
  · nlinarith [mul_nonneg r0 s0]

variable [Fintype I]

/-- **The first part of the bound.** The second sum is the mean of `∑ i, h i * (h i - 1)`, where
`h i` is the number of conflicts of the row `i`. -/
theorem le_mean_sq (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1)
    (half : Half G w) (hn : 2 ≤ Fintype.card I) :
    (Fintype.card I * (Fintype.card I - 1) / 4 : ℝ) +
        2 * ∑ i, ∑ u, w i u * ∑ j, load G w i j u * (∑ k, load G w i k u - load G w i j u) ≤
      mean w fun x ↦ (Fintype.card I - ∑ i, ∑ j, conf G (x i) (x j)) *
        (Fintype.card I - ∑ i, ∑ j, conf G (x i) (x j) - 1) := by
  let D (x : I → V) : ℝ := ∑ i, ∑ j, dev G w i j (x i) (x j)
  let R (x : I → V) : ℝ := 2 * ∑ k, ∑ l, load G w k l (x k) - ∑ i, ∑ j, meet G w i j
  let Λ : ℝ := ∑ i, ∑ j, meet G w i j
  have le (i j : I) (u : V) (hu : w i u ≠ 0) : load G w i j u ≤ 1 / 2 :=
    (single_le_sum (f := fun j ↦ load G w i j u) (fun j _ ↦ load_nonneg w0 i j u)
      (mem_univ j)).trans (half i u hu)
  have split (x : I → V) : ∑ i, ∑ j, conf G (x i) (x j) = D x + R x := by
    have h : ∑ i, ∑ j, load G w j i (x j) = ∑ i, ∑ j, load G w i j (x i) := sum_comm
    simp only [D, R, dev, sum_add_distrib, sum_sub_distrib, h]
    ring
  have mD (f : V → ℝ) (i j k : I) : mean w (fun x ↦ dev G w i j (x i) (x j) * f (x k)) = 0 := by
    by_cases h : i = j
    · subst h
      simp [dev_self, mean]
    by_cases hk : i = k
    · subst hk
      rw [mean_update w1 j]
      simp only [update_self, update_of_ne h, dev_symm i j, ← mul_assoc, ← sum_mul,
        sum_dev w1 (Ne.symm h), zero_mul]
      simp [mean]
    · rw [mean_update w1 i]
      simp only [update_self, update_of_ne (Ne.symm h), update_of_ne (Ne.symm hk), ← mul_assoc,
        ← sum_mul, sum_dev w1 h, zero_mul]
      simp [mean]
  have mD1 : mean w D = 0 := by
    simp only [D, mean_sum]
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    simpa using mD (fun _ ↦ 1) i j i
  have mDR : mean w (fun x ↦ D x * R x) = 0 := by
    have h (x : I → V) : D x * R x = 2 * (∑ k, ∑ l, ∑ i, ∑ j,
        dev G w i j (x i) (x j) * load G w k l (x k)) - Λ * D x := by
      simp only [← sum_mul, ← mul_sum]
      ring
    have h1 (k l i j : I) := mD (load G w k l) i j k
    simp only [h, mean_sub, mean_mul_left, mean_sum, mD1, h1, sum_const_zero, mul_zero, sub_zero]
  have mR : mean w R = Λ := by
    have h (k l : I) : mean w (fun x ↦ load G w k l (x k)) = meet G w k l := mean_one w1 k _
    simp only [R, mean_sub, mean_mul_left, mean_sum, h, mean_const w1]
    ring
  have mR2 : Λ ^ 2 ≤ mean w fun x ↦ R x ^ 2 := by
    have h : 0 ≤ mean w fun x ↦ (R x - Λ) ^ 2 := by
      simpa [mean] using mean_mono w0 (f := fun _ ↦ 0) fun x _ ↦ sq_nonneg (R x - Λ)
    have e (x : I → V) : (R x - Λ) ^ 2 = R x ^ 2 - 2 * Λ * R x + Λ ^ 2 := by ring
    simp only [e, mean_add, mean_sub, mean_mul_left, mean_const w1, mR] at h
    linarith
  have mD2 : Λ / 2 + 2 * ∑ i, ∑ u, w i u * ∑ j, load G w i j u *
      (∑ k, load G w i k u - load G w i j u) ≤ mean w fun x ↦ D x ^ 2 := by
    have h (x : I → V) : D x ^ 2 =
        ∑ i, ∑ j, ∑ k, ∑ l, dev G w i j (x i) (x j) * dev G w k l (x k) (x l) := by
      simp only [D, sq, ← sum_mul, ← mul_sum]
    simp only [h, mean_sum, sum_mean_dev_mul_dev w1]
    let σ (i j : I) : ℝ := ∑ u, w i u * (load G w i j u * (1 / 2 - load G w i j u))
    have h1 (i j : I) : meet G w i j / 2 + σ i j + σ j i ≤
        2 * mean w fun x ↦ dev G w i j (x i) (x j) ^ 2 := by
      by_cases hij : i = j
      · subst hij
        simp [dev_self, mean, meet, load, σ]
      · rw [mean_pair w1 hij fun u v ↦ dev G w i j u v ^ 2]
        have := le_sum_dev_sq w0 w1 hij (le i j) (le j i)
        simp only [σ]
        linarith
    refine le_trans ?_ (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h1 i j)
    have h2 : ∑ i, ∑ j, σ j i = ∑ i, ∑ j, σ i j := sum_comm
    have h3 : ∑ i, ∑ u, w i u * ∑ j, load G w i j u * (∑ k, load G w i k u - load G w i j u) ≤
        ∑ i, ∑ j, σ i j := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [sum_comm]
      refine sum_le_sum fun u _ ↦ ?_
      rw [← mul_sum]
      by_cases hu : w i u = 0
      · simp [hu]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (w0 i u)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (half i u hu) _) (load_nonneg w0 i j u)
    simp only [sum_add_distrib, h2, ← sum_div]
    linarith
  have hΛ : Λ ≤ Fintype.card I / 2 := by
    have h (i : I) : ∑ j, meet G w i j ≤ 1 / 2 := by
      simp only [meet]
      rw [sum_comm]
      refine (sum_le_sum (g := fun u ↦ w i u * (1 / 2)) fun u _ ↦ ?_).trans_eq
        (by rw [← sum_mul, w1, one_mul])
      rw [← mul_sum]
      by_cases hu : w i u = 0
      · simp [hu]
      · exact mul_le_mul_of_nonneg_left (half i u hu) (w0 i u)
    refine (sum_le_sum fun i _ ↦ h i).trans_eq ?_
    simp [div_eq_mul_inv]
  have e (x : I → V) : (Fintype.card I - ∑ i, ∑ j, conf G (x i) (x j)) *
      (Fintype.card I - ∑ i, ∑ j, conf G (x i) (x j) - 1) =
        D x ^ 2 + 2 * (D x * R x) + R x ^ 2 - (2 * Fintype.card I - 1) * D x -
          (2 * Fintype.card I - 1) * R x + Fintype.card I * (Fintype.card I - 1) := by
    rw [split]
    ring
  simp only [e, mean_add, mean_sub, mean_mul_left, mean_const w1, mD1, mDR, mR]
  have hn' : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hΛ) (by linarith : 0 ≤ (Fintype.card I : ℝ) - 2),
    mul_nonneg (sub_nonneg.mpr hΛ) (sub_nonneg.mpr hΛ)]

end ClearRows.Pairs
