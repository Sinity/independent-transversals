module

public import ClearRows.Systems.Mean
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Rows of labels with conflicts

A row `i` has weights `w i` on the labels, and the conflicts are the edges of a graph on the labels.
A choice `x` takes one label from each row.

* `clearRows G x`: the number of clear rows in the choice `x`.
* `rowLoad G w j u`: the weight of the labels of row `j` that are in conflict with `u`.
* `Half G w`: the conflict load of every label is at most `1 / 2`.
-/

@[expose] public section

namespace ClearRows

open Finset

variable {I V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One if the labels are in conflict, and zero otherwise. -/
def conf (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- The number of clear rows: their label has no conflict with the label of another row. -/
def clearRows [Fintype I] (x : I → V) : ℕ := #{i | ∀ j, ¬ G.Adj (x i) (x j)}

variable {G}

lemma conf_nonneg (u v : V) : 0 ≤ conf G u v := by unfold conf; split_ifs <;> norm_num

lemma conf_le_one (u v : V) : conf G u v ≤ 1 := by unfold conf; split_ifs <;> norm_num

lemma conf_self (u : V) : conf G u u = 0 := by simp [conf]

lemma conf_symm (u v : V) : conf G u v = conf G v u := by simp [conf, G.adj_comm]

/-- The names of the rows do not matter. -/
lemma clearRows_comp {J : Type*} [Fintype I] [Fintype J] (x : I → V) (e : J ≃ I) :
    clearRows G (x ∘ e) = clearRows G x := by
  refine card_equiv e fun i ↦ ?_
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun h j ↦ by simpa using h (e.symm j), fun h j ↦ h (e j)⟩

variable [Fintype V] {w : I → V → ℝ}

variable (G) in
/-- The conflict load of the label `u` in the row `j`. -/
def rowLoad (w : I → V → ℝ) (j : I) (u : V) : ℝ := ∑ v, w j v * conf G u v

lemma rowLoad_nonneg (w0 : ∀ i u, 0 ≤ w i u) (j : I) (u : V) : 0 ≤ rowLoad G w j u :=
  sum_nonneg fun v _ ↦ mul_nonneg (w0 j v) (conf_nonneg u v)

variable [DecidableEq I]

variable (G) in
/-- The conflict load of the label `u` of row `i` in row `j`; it is zero for `j = i`. -/
def load (w : I → V → ℝ) (i j : I) (u : V) : ℝ := if i = j then 0 else rowLoad G w j u

lemma load_nonneg (w0 : ∀ i u, 0 ≤ w i u) (i j : I) (u : V) : 0 ≤ load G w i j u := by
  unfold load
  split_ifs
  exacts [le_rfl, rowLoad_nonneg w0 j u]

variable [Fintype I]

lemma sum_load (i : I) (u : V) :
    ∑ j, load G w i j u = ∑ j ∈ univ.erase i, rowLoad G w j u := by
  rw [← add_sum_erase _ _ (mem_univ i), load, ite_eq_left rfl, zero_add]
  exact sum_congr rfl fun j hj ↦ ite_eq_right (ne_of_mem_erase hj).symm

variable (G) in
/-- The conflict load of every label is at most `1 / 2`. Labels without weight do not count. -/
def Half (w : I → V → ℝ) : Prop := ∀ i u, w i u ≠ 0 → ∑ j, load G w i j u ≤ 1 / 2

/-- The conflict load in some of the other rows. -/
lemma Half.sum_le (half : Half G w) (w0 : ∀ i u, 0 ≤ w i u) {i : I} {u : V} (hu : w i u ≠ 0)
    {s : Finset I} (hs : i ∉ s) : ∑ j ∈ s, rowLoad G w j u ≤ 1 / 2 := by
  refine (sum_le_sum_of_subset_of_nonneg (fun j hj ↦ mem_erase.mpr
    ⟨ne_of_mem_of_not_mem hj hs, mem_univ j⟩) fun j _ _ ↦ rowLoad_nonneg w0 j u).trans ?_
  exact (sum_load i u).symm.trans_le (half i u hu)

lemma Half.rowLoad_le (half : Half G w) (w0 : ∀ i u, 0 ≤ w i u) {i j : I} (hij : i ≠ j) {u : V}
    (hu : w i u ≠ 0) : rowLoad G w j u ≤ 1 / 2 := by
  simpa using half.sum_le w0 hu (s := {j}) (by simpa using hij)

/-- The condition passes to a part of the rows. -/
lemma Half.comp {J : Type*} [Fintype J] [DecidableEq J] (half : Half G w) (w0 : ∀ i u, 0 ≤ w i u)
    {f : J → I} (hf : Function.Injective f) : Half G (w ∘ f) := by
  intro i u hu
  refine le_trans ?_ (half (f i) u hu)
  have e (j : J) : load G (w ∘ f) i j u = load G w (f i) (f j) u := by
    simp [load, rowLoad, hf.eq_iff]
  simp only [e]
  rw [← sum_image (f := fun j ↦ load G w (f i) j u) hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ load_nonneg w0 _ j u

end ClearRows
