module

public import ClearRows.Systems.Conflicts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weights of the conflicts between two rows

* `link G w i j`: the weight of the pairs of labels of the rows `i` and `j` that are in conflict.
* `share G w i j`: the weight of the labels of row `i` that have conflicts with row `j`.
* `SimpleRows G w s`: every label of a row in `s` has conflicts with one other row only.

The weights of a row need not have the sum `1` here.
-/

@[expose] public section

namespace ClearRows

open Finset

variable {I V : Type*} (G : SimpleGraph V)

/-- Every label of a row in `s` has conflicts with one other row only. Labels without weight do not
count. -/
def SimpleRows (w : I → V → ℝ) (s : Finset I) : Prop := ∀ i ∈ s, ∀ j k u v v',
  i ≠ j → i ≠ k → w i u ≠ 0 → w j v ≠ 0 → w k v' ≠ 0 → G.Adj u v → G.Adj u v' → j = k

variable [DecidableRel G.Adj] [Fintype V]

/-- The weight of the pairs of labels of two rows that are in conflict. -/
def link (w : I → V → ℝ) (i j : I) : ℝ := ∑ u, w i u * rowLoad G w j u

/-- The weight of the labels of row `i` that have conflicts with row `j`. -/
noncomputable def share (w : I → V → ℝ) (i j : I) : ℝ :=
  ∑ u, w i u * if ∃ v, w j v ≠ 0 ∧ G.Adj u v then 1 else 0

variable {G} {w : I → V → ℝ}

lemma link_eq (i j : I) : link G w i j = ∑ u, ∑ v, w i u * w j v * conf G u v := by
  simp only [link, rowLoad, mul_sum, mul_assoc]

lemma link_symm (i j : I) : link G w i j = link G w j i := by
  rw [link_eq, link_eq, sum_comm]
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ by rw [conf_symm, mul_comm (w i u)]

variable (w0 : ∀ i u, 0 ≤ w i u)

include w0

lemma link_nonneg (i j : I) : 0 ≤ link G w i j :=
  sum_nonneg fun u _ ↦ mul_nonneg (w0 i u) (rowLoad_nonneg w0 j u)

lemma share_nonneg (i j : I) : 0 ≤ share G w i j :=
  sum_nonneg fun u _ ↦ mul_nonneg (w0 i u) (by split_ifs <;> norm_num)

lemma link_le_mul (i j : I) : link G w i j ≤ share G w i j * share G w j i := by
  have ind (c : Prop) [Decidable c] : (0 : ℝ) ≤ if c then 1 else 0 := by split_ifs <;> norm_num
  rw [link_eq, share, share, sum_mul_sum]
  refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
  by_cases hu : w i u = 0
  · simp [hu]
  by_cases hv : w j v = 0
  · simp [hv]
  by_cases h : G.Adj u v
  · rw [conf, ite_eq_left h, ite_eq_left ⟨v, hv, h⟩, ite_eq_left ⟨u, hu, h.symm⟩]
    simp
  · rw [conf, ite_eq_right h, mul_zero]
    exact mul_nonneg (mul_nonneg (w0 i u) (ind _)) (mul_nonneg (w0 j v) (ind _))

omit w0 in
/-- A label without conflicts in row `j` has no conflict load there. -/
lemma rowLoad_eq_zero {j : I} {u : V} (h : ¬ ∃ v, w j v ≠ 0 ∧ G.Adj u v) : rowLoad G w j u = 0 := by
  push Not at h
  refine sum_eq_zero fun v _ ↦ ?_
  by_cases hv : w j v = 0
  · simp [hv]
  · simp [conf, h v hv]

lemma link_le_share {i j : I} (half : ∀ u, w i u ≠ 0 → rowLoad G w j u ≤ 1 / 2) :
    2 * link G w i j ≤ share G w i j := by
  rw [link, share, mul_sum]
  refine sum_le_sum fun u _ ↦ ?_
  by_cases hu : w i u = 0
  · simp [hu]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (w0 i u)
  split_ifs with h
  · linarith [half u hu]
  · simp [rowLoad_eq_zero h]

lemma sum_share_le [Fintype I] [DecidableEq I] {s : Finset I} (one : SimpleRows G w s) {i : I}
    (hi : i ∈ s) :
    ∑ j ∈ univ.erase i, share G w i j ≤ ∑ u, w i u := by
  unfold share
  rw [sum_comm]
  refine sum_le_sum fun u _ ↦ ?_
  by_cases hu : w i u = 0
  · simp [hu]
  rw [← mul_sum]
  refine mul_le_of_le_one_right (w0 i u) ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have : #{j ∈ univ.erase i | ∃ v, w j v ≠ 0 ∧ G.Adj u v} ≤ 1 := by
    refine card_le_one.mpr fun j hj k hk ↦ ?_
    obtain ⟨hj, v, hv, h2⟩ := mem_filter.mp hj
    obtain ⟨hk, v', hv', h3⟩ := mem_filter.mp hk
    exact one i hi j k u v v' (ne_of_mem_erase hj).symm (ne_of_mem_erase hk).symm hu hv hv' h2 h3
  exact_mod_cast this

end ClearRows
