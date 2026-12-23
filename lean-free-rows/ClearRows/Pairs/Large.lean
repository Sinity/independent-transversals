module

public import ClearRows.Pairs.Label
import ClearRows.Pairs.Variance
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The bound for at least six rows

* `le_mean_of_six_le`: the mean of `u * (u - 1)` is at least `n * (n - 1) / 4`, where `u` is the
  number of clear rows.
-/

@[expose] public section

namespace ClearRows.Pairs

open Finset Function

variable {I V : Type*} [Fintype I]

variable [DecidableEq I] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The number of conflicts of the row `i`. -/
lemma sum_conf_eq_hits (x : I → V) (i : I) :
    ∑ j, conf G (x i) (x j) = hits (fun _ ↦ conf G (x i)) (univ.erase i) x := by
  rw [hits, ← add_sum_erase _ _ (mem_univ i), conf_self, zero_add]

omit [DecidableEq I] in
/-- The clear rows are counted by all rows and all conflicts, with a correction. -/
lemma clearRows_eq (x : I → V) : (clearRows G x : ℝ) =
    ∑ i, (1 - ∑ j, conf G (x i) (x j) + over (∑ j, conf G (x i) (x j))) := by
  classical
  rw [clearRows, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  obtain ⟨m, hm⟩ := hits_eq_natCast (b := fun _ ↦ conf G (x i))
    (fun _ v ↦ by unfold conf; split_ifs <;> simp) (univ.erase i) x
  rw [sum_conf_eq_hits, hm]
  have h : (∀ j, ¬ G.Adj (x i) (x j)) ↔ m = 0 := by
    rw [← sum_conf_eq_hits] at hm
    rw [← Nat.cast_eq_zero (R := ℝ), ← hm, sum_eq_zero_iff_of_nonneg fun j _ ↦ conf_nonneg _ _]
    simp [conf]
  rcases m with _ | m
  · simp [h, over_zero]
  · rw [ite_eq_right (by simp [h]), Nat.cast_add_one, over_add_one (Nat.cast_nonneg m)]
    simp

/-- The correction for the row `i`. -/
lemma over_mul_le (x : I → V) (i : I) : over (∑ j, conf G (x i) (x j)) *
    (2 * #(univ.erase i) - 3 * ∑ j, conf G (x i) (x j) - ∑ j ∈ univ.erase i,
      ∑ k ∈ (univ.erase i).erase j, (2 - conf G (x i) (x j)) * conf G (x j) (x k)) ≤
    over (∑ j, conf G (x i) (x j)) *
      (2 * clearRows G x - 1 - ∑ j, over (∑ k, conf G (x j) (x k))) := by
  let h (j : I) : ℝ := ∑ k, conf G (x j) (x k)
  change over (h i) * (_ - 3 * h i - _) ≤ over (h i) * (_ - ∑ j, over (h j))
  rcases le_or_gt (h i) 1 with h1 | h1
  · simp [over, h1]
  refine mul_le_mul_of_nonneg_left ?_ (over_nonneg _)
  have e : 2 * (clearRows G x : ℝ) - ∑ j, over (h j) = ∑ j, (2 - 2 * h j + over (h j)) := by
    rw [clearRows_eq, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  have hi : 2 - 2 * h i + over (h i) = 1 - h i := by
    rw [over, max_eq_left (by linarith)]
    ring
  have hj (j : I) (hj : j ∈ univ.erase i) : 2 - 2 * conf G (x i) (x j) -
      ∑ k ∈ (univ.erase i).erase j, (2 - conf G (x i) (x j)) * conf G (x j) (x k) ≤
        2 - 2 * h j + over (h j) := by
    have h2 : h j = conf G (x i) (x j) + ∑ k ∈ (univ.erase i).erase j, conf G (x j) (x k) := by
      simp only [h]
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hj, conf_self, zero_add, conf_symm]
    have h3 : 0 ≤ ∑ k ∈ (univ.erase i).erase j, conf G (x j) (x k) :=
      sum_nonneg fun k _ ↦ conf_nonneg _ _
    rw [← mul_sum, h2]
    have h4 : conf G (x i) (x j) = 0 ∨ conf G (x i) (x j) = 1 := by
      unfold conf
      split_ifs <;> simp
    rcases h4 with h4 | h4 <;> rw [h4]
    · linarith [over_nonneg (0 + ∑ k ∈ (univ.erase i).erase j, conf G (x j) (x k))]
    · rw [add_comm 1, over_add_one h3]
      linarith
  have h5 := sum_le_sum hj
  have h6 : ∑ j ∈ univ.erase i, conf G (x i) (x j) = h i := by
    simp only [h]
    rw [← add_sum_erase _ _ (mem_univ i), conf_self, zero_add]
  have h7 : 2 * (clearRows G x : ℝ) - ∑ j, over (h j) =
      1 - h i + ∑ j ∈ univ.erase i, (2 - 2 * h j + over (h j)) := by
    rw [e, ← add_sum_erase _ _ (mem_univ i), hi]
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, h6, sum_const, nsmul_eq_mul] at h5
  linarith

variable [Fintype V] {w : I → V → ℝ}

/-- **The bound for at least six rows.** -/
theorem le_mean_of_six_le (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1)
    (half : Half G w) (hn : 6 ≤ Fintype.card I) :
    (Fintype.card I * (Fintype.card I - 1) / 4 : ℝ) ≤
      mean w fun x ↦ (clearRows G x * (clearRows G x - 1) : ℝ) := by
  let Z (x : I → V) : ℝ := ∑ i, ∑ j, conf G (x i) (x j)
  let e (x : I → V) : ℝ := ∑ i, over (∑ j, conf G (x i) (x j))
  have first := le_mean_sq w0 w1 half (by omega)
  have split (x : I → V) : (clearRows G x * (clearRows G x - 1) : ℝ) =
      (Fintype.card I - Z x) * (Fintype.card I - Z x - 1) +
        ∑ i, over (∑ j, conf G (x i) (x j)) * (2 * clearRows G x - 1 - e x) := by
    have h : (clearRows G x : ℝ) = Fintype.card I - Z x + e x := by
      rw [clearRows_eq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        mul_one]
    rw [← sum_mul]
    change _ = _ + e x * _
    rw [h]
    ring
  have row (i : I) : -2 * ∑ u, w i u * ∑ j, load G w i j u *
      (∑ k, load G w i k u - load G w i j u) ≤ mean w fun x ↦
        over (∑ j, conf G (x i) (x j)) * (2 * clearRows G x - 1 - e x) := by
    refine le_trans ?_ (mean_mono w0 fun x _ ↦ over_mul_le x i)
    simp only [sum_conf_eq_hits]
    rw [mean_update w1 i, mean_sum, mul_sum]
    refine sum_le_sum fun u _ ↦ ?_
    rw [mean_mul_left]
    by_cases hu : w i u = 0
    · simp [hu]
    have hm : load G w i i u = 0 := by simp [load]
    have hJ (j : I) (hj : j ∈ univ.erase i) : load G w i j u = ∑ v, w j v * conf G u v := by
      rw [load, ite_eq_right (ne_of_mem_erase hj).symm, rowLoad]
    have small : ∑ j ∈ univ.erase i, ∑ v, w j v * conf G u v ≤ 1 / 2 := by
      rw [← sum_congr rfl hJ]
      refine le_trans (le_of_eq ?_) (half i u hu)
      rw [← add_sum_erase _ _ (mem_univ i), hm, zero_add]
    have h := label_bound (b := fun _ ↦ conf G u) (fun _ v ↦ by unfold conf; split_ifs <;> simp) G
      w0 w1 (fun _ ↦ rfl) (J := univ.erase i)
      (by rw [card_erase_of_mem (mem_univ i), card_univ]; omega)
      (fun j _ v hv ↦ (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun k _ _ ↦ load_nonneg w0 j k v).trans (half j v hv)) small
    have e1 : ∑ j, load G w i j u * (∑ k, load G w i k u - load G w i j u) =
        ∑ j ∈ univ.erase i, (∑ v, w j v * conf G u v) *
          ∑ k ∈ (univ.erase i).erase j, ∑ v, w k v * conf G u v := by
      rw [← add_sum_erase _ _ (mem_univ i), hm, zero_mul, zero_add]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [← sum_congr rfl fun k hk ↦ hJ k (mem_of_mem_erase hk), ← hJ j hj,
        ← add_sum_erase _ _ (mem_univ i), hm, zero_add, ← add_sum_erase _ _ hj, add_sub_cancel_left]
    rw [mul_left_comm, e1]
    refine mul_le_mul_of_nonneg_left (h.trans_eq (congrArg _ (funext fun x ↦ ?_))) (w0 i u)
    have e2 (j : I) (hj : j ∈ univ.erase i) : update x i u j = x j :=
      update_of_ne (ne_of_mem_erase hj) _ _
    have e3 : hits (fun _ ↦ conf G u) (univ.erase i) (update x i u) =
        hits (fun _ ↦ conf G u) (univ.erase i) x :=
      sum_congr rfl fun j hj ↦ by rw [e2 j hj]
    simp only [update_self, e3]
    refine congrArg _ (congrArg _ (sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ ?_))
    rw [e2 j hj, e2 k (mem_of_mem_erase hk)]
  have h := sum_le_sum fun i (_ : i ∈ univ) ↦ row i
  rw [← mul_sum] at h
  simp only [split, mean_add, mean_sum]
  linarith

end ClearRows.Pairs
