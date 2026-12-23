module

public import ClearRows.NearRing.Equality
public import ClearRows.RingBlocks.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The added conflicts are at most the missing ones

* `sum_plain_le_cut`: the added conflicts of two labels in the same halves, for both bases, have at
  most the measure of the missing pairs, where each place counts at most `1 / 500`.
-/

@[expose] public section

namespace ClearRows.RingBlocks

open Finset Function NearRing

variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {a : ZMod n → V → Bool} {P : ZMod n → V → ℝ}

variable (G a P) in
/-- Twice the weight of the ring conflicts that a label does not have. -/
def lost (i : ZMod n) (u : V) : ℝ :=
  2 * if a i u then ∑ v, P (i - 1) v * lack G a (i - 1) v u else ∑ v, P (i + 1) v * lack G a i u v

/-- All loads are at most `1 / 2`, so added conflicts need missing ones. -/
lemma sum_near_le_lost (h : Rows P a) (h3 : 3 ≤ n) {i : ZMod n} {u : V}
    (load : ∑ k ∈ univ.erase i, ∑ v, (if G.Adj u v then P k v else 0) ≤ 1 / 2) :
    ∑ k ∈ univ.erase i, near G a P i k u ≤ lost G a P i u := by
  have hne (j : ZMod n) : j + 1 ≠ j := by
    simpa using (cast_ne (n := n) (a := j.val) (b := j.val + 1) (by omega) (by omega)).symm
  -- The row with which `u` can have ring conflicts.
  obtain ⟨j, y, hji, hy, hR⟩ : ∃ j y, j ≠ i ∧
      (∀ k v, k ≠ i → (place i (a i u) = place k (a k v) ↔ k = j ∧ a k v = y)) ∧
        lost G a P i u = 2 * ∑ v, if a j v = y ∧ ¬ G.Adj u v then P j v else 0 := by
    cases hau : a i u
    · refine ⟨i + 1, true, hne i, fun k v hk ↦ ?_, ?_⟩
      · cases a k v <;> simp [place, hk.symm, eq_sub_iff_add_eq, eq_comm]
      · simp [lost, lack, hau]
    · refine ⟨i - 1, false, fun e ↦ hne (i - 1) (by rw [sub_add_cancel, e]), fun k v hk ↦ ?_, ?_⟩
      · cases a k v <;> simp [place, hk.symm, eq_comm]
      · simp [lost, lack, hau, G.adj_comm u]
  have e1 : ∑ v, (if a j v = y then P j v else 0) = 1 / 2 := by
    cases y
    · rw [← h.sum_false j]
      exact sum_congr rfl fun v _ ↦ by cases a j v <;> simp
    · exact h.sum_true j
  have e2 : ∑ k ∈ univ.erase i, ∑ v, (if G.Adj u v then P k v else 0) =
      ∑ k ∈ univ.erase i, ∑ v, (P k v * if Added G a i k u v then 1 else 0) +
        ∑ v, if a j v = y ∧ G.Adj u v then P j v else 0 := by
    rw [← sum_ite_eq_of_mem' (univ.erase i) j (fun k ↦ ∑ v, if a k v = y ∧ G.Adj u v then P k v
      else 0) (mem_erase.mpr ⟨hji, mem_univ _⟩), ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have this (v : V) := hy k v (ne_of_mem_erase hk)
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl, ← sum_add_distrib]
      refine sum_congr rfl fun v _ ↦ ?_
      have hAdd : Added G a i k u v ↔ G.Adj u v ∧ ¬ a k v = y :=
        and_congr_right fun _ ↦ not_congr ((this v).trans (and_iff_right rfl))
      by_cases hA : G.Adj u v <;> by_cases ha : a k v = y <;> simp [hAdd, hA, ha]
    · rw [ite_eq_right hkj, add_zero]
      exact sum_congr rfl fun v _ ↦ by simp [Added, this, hkj]
  have e3 : ∑ v, (if a j v = y then P j v else 0) =
      ∑ v, (if a j v = y ∧ G.Adj u v then P j v else 0) +
        ∑ v, if a j v = y ∧ ¬ G.Adj u v then P j v else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ ↦ by
      by_cases hA : G.Adj u v <;> by_cases ha : a j v = y <;> simp [hA, ha]
  rw [hR]
  simp only [near, ← mul_sum]
  linarith

omit [NeZero n] in
/-- The mean for the labels of one half. -/
lemma sum_half_min_le (h : Rows P a) (i : ZMod n) (c : Bool) :
    ∑ u, (if a i u = c then P i u else 0) * min (1 / 500) (lost G a P i u) ≤
      cut G a P (if c then i - 1 else i) / 2 := by
  have h0 (u : V) : 0 ≤ if a i u = c then P i u else 0 := by
    split_ifs
    exacts [h.nonneg i u, le_rfl]
  have half : ∑ u, (if a i u = c then P i u else 0) = 1 / 2 := by
    cases c
    · rw [← h.sum_false i]
      exact sum_congr rfl fun u _ ↦ by cases a i u <;> simp
    · exact h.sum_true i
  have h1 : ∑ u, (if a i u = c then P i u else 0) * min (1 / 500) (lost G a P i u) ≤
      1 / 2 * (1 / 500) := by
    rw [← half, sum_mul]
    exact sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (h0 u)
  have h2 : ∑ u, (if a i u = c then P i u else 0) * min (1 / 500) (lost G a P i u) ≤
      miss G a P (if c then i - 1 else i) / 2 := by
    refine (sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (min_le_right _ _) (h0 u)).trans
      (le_of_eq ?_)
    cases c
    · simp only [miss, Bool.false_eq_true, ite_false]
      rw [mul_div_right_comm, mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      cases hu : a i u
      · simp only [lost, hu, ite_true, Bool.false_eq_true, ite_false, mul_sum]
        exact sum_congr rfl fun v _ ↦ by ring
      · simp [lack, hu]
    · simp only [miss, ite_true]
      rw [mul_div_right_comm, sum_comm, mul_sum]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [sub_add_cancel]
      cases hu : a i u
      · simp [lack, hu]
      · simp only [lost, hu, ite_true, mul_sum]
        exact sum_congr rfl fun v _ ↦ by ring
  rw [cut, le_div_iff₀ two_pos]
  exact le_min (by linarith) (by linarith)

/-- **The added conflicts in the same halves.** -/
theorem sum_plain_le_cut (h : Close G a P) (load : ∀ i u, P i u ≠ 0 →
    ∑ k ∈ univ.erase i, ∑ v, (if G.Adj u v then P k v else 0) ≤ 1 / 2) :
    ∑ u, ∑ v, plain G a P true u v + ∑ u, ∑ v, plain G a P false u v ≤
      2 * ∑ p, cut G a P p := by
  have R := h.toRows
  have h1 {u v : ZMod n} (huv : u ≠ v) : plain G a P true u v + plain G a P false u v ≤
      2 * ∑ y, P u y * near G a P u v y := by
    have e (b : Bool) : plain G a P b u v = ∑ y, ∑ z, P u y * P v z *
        ((if a u y = b then 2 else 0) * (if a v z = b then 2 else 0) *
          if Added G a u v y z then 1 else 0) := by
      rw [← mean_pair h.sum_one huv]
      refine congrArg _ (funext fun x ↦ ?_)
      rw [pat, prod_pair huv, hit]
    rw [e, e, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    rw [near, ← sum_add_distrib, mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun z _ ↦ ?_
    have h2 := mul_nonneg (mul_nonneg (h.nonneg u y) (h.nonneg v z))
      (by split_ifs <;> norm_num : (0 : ℝ) ≤ if Added G a u v y z then 1 else 0)
    cases a u y <;> cases a v z <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true,
      ite_false] <;> linarith
  have h2 (u : ZMod n) : ∑ v, (plain G a P true u v + plain G a P false u v) ≤
      cut G a P (u - 1) + cut G a P u := by
    rw [← sum_erase_add _ _ (mem_univ u), plain_self, plain_self, add_zero, add_zero]
    refine (sum_le_sum fun v hv ↦ h1 (ne_of_mem_erase hv).symm).trans ?_
    rw [← mul_sum, sum_comm]
    simp only [← mul_sum]
    have h3 : ∑ y, P u y * ∑ v ∈ univ.erase u, near G a P u v y ≤
        ∑ y, P u y * min (1 / 500) (lost G a P u y) := by
      refine sum_le_sum fun y _ ↦ ?_
      by_cases hy : P u y = 0
      · simp [hy]
      · exact mul_le_mul_of_nonneg_left
          (le_min (h.load u y hy) (sum_near_le_lost R h.three (load u y hy))) (h.nonneg u y)
    have h4 : ∑ y, P u y * min (1 / 500) (lost G a P u y) =
        ∑ y, (if a u y = true then P u y else 0) * min (1 / 500) (lost G a P u y) +
          ∑ y, (if a u y = false then P u y else 0) * min (1 / 500) (lost G a P u y) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ ↦ by cases a u y <;> simp
    have h5 := sum_half_min_le (G := G) R u true
    have h6 := sum_half_min_le (G := G) R u false
    simp only [ite_true, Bool.false_eq_true, ite_false] at h5 h6
    rw [h4] at h3
    linarith
  have h7 : ∑ u, cut G a P (u - 1) = ∑ u, cut G a P u :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod n)) (cut G a P)
  rw [← sum_add_distrib]
  simp only [← sum_add_distrib]
  refine (sum_le_sum fun u _ ↦ h2 u).trans (le_of_eq ?_)
  rw [sum_add_distrib, h7, two_mul]

end ClearRows.RingBlocks
