module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Families of full transversals

Rows are indexed by `ι`, the labels of a row by `κ`, and a full transversal is a function `ι → κ`.
A family is closed if a free label may always be written into its row.
-/

namespace ConstantTen

open Finset Function

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (G : SimpleGraph (ι × κ)) [DecidableRel G.Adj]

/-- The rows whose label in `X` blocks the label `v`. -/
def bl (X : ι → κ) (v : ι × κ) : Finset ι := {j | G.Adj v (j, X j)}

/-- The number of neighbours of `u` in row `j`. -/
def deg (u : ι × κ) (j : ι) : ℕ := #{b | G.Adj u (j, b)}

/-- A graph of maximum degree at most `d` on rows of `2d` labels without edges inside rows, and a
family of independent transversals that is closed under writing free labels. -/
structure Closed (d : ℕ) (F : Finset (ι → κ)) : Prop where
  pos : 1 ≤ d
  size : Fintype.card κ = 2 * d
  rows : ∀ u v, G.Adj u v → u.1 ≠ v.1
  degree : ∀ v, #{w | G.Adj v w} ≤ d
  indep : ∀ X ∈ F, ∀ i j, ¬ G.Adj (i, X i) (j, X j)
  move : ∀ X ∈ F, ∀ v : ι × κ, bl G X v = ∅ → update X v.1 v.2 ∈ F

variable {G} {d : ℕ} {F : Finset (ι → κ)} {X : ι → κ} {u v : ι × κ} {j : ι}

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem mem_bl : j ∈ bl G X v ↔ G.Adj v (j, X j) := by simp [bl]

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem bl_eq_empty : bl G X v = ∅ ↔ ∀ j, ¬ G.Adj v (j, X j) := by
  simp [bl, filter_eq_empty_iff]

omit [DecidableEq ι] [DecidableEq κ] in
theorem sum_deg (u : ι × κ) : ∑ j, deg G u j = #{w | G.Adj u w} := by
  simp only [deg, card_filter, Fintype.sum_prod_type]

namespace Closed

variable (h : Closed G d F)
include h

omit [DecidableEq κ] in
theorem d_pos : (0 : ℝ) < d := by exact_mod_cast h.pos

omit [DecidableEq κ] in
theorem sum_deg_le (u : ι × κ) : ∑ j, deg G u j ≤ d := (sum_deg u).trans_le (h.degree u)

omit [DecidableEq κ] in
theorem deg_le (u : ι × κ) (j : ι) : deg G u j ≤ d :=
  (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans (h.sum_deg_le u)

omit [DecidableEq κ] in
theorem deg_self (u : ι × κ) : deg G u u.1 = 0 := by
  simp only [deg, card_eq_zero, filter_eq_empty_iff]
  exact fun b _ hb ↦ h.rows _ _ hb rfl

omit [DecidableEq κ] in
theorem self_notMem (X : ι → κ) (v : ι × κ) : v.1 ∉ bl G X v := fun hv ↦
  h.rows _ _ (mem_bl.1 hv) rfl

omit [DecidableEq κ] in
/-- One label blocks at most `d` labels. -/
theorem blocked_le (X : ι → κ) (j : ι) : #{v | j ∈ bl G X v} ≤ d := by
  simpa [G.adj_comm] using h.degree (j, X j)

omit [DecidableEq κ] in
/-- Two labels in different rows that a transversal pair does not block can be written in turn. -/
theorem move_two (hX : X ∈ F) {y : ι × κ} (hy : bl G X y = ∅) (hu : bl G X u ⊆ {y.1})
    (huy : ¬ G.Adj u y) : update (update X y.1 y.2) u.1 u.2 ∈ F := by
  refine h.move _ (h.move X hX y hy) u (bl_eq_empty.2 fun j hj ↦ ?_)
  by_cases e : j = y.1
  · subst e
    simp at hj
    exact huy hj
  · rw [update_of_ne e] at hj
    exact e (by simpa using hu (mem_bl.2 hj))

omit [DecidableEq κ] in
theorem move_three (hX : X ∈ F) {y z : ι × κ} (hz : bl G X z = ∅) (hy : bl G X y ⊆ {z.1})
    (hyz : ¬ G.Adj y z) (hu : bl G X u ⊆ {y.1, z.1}) (huy : ¬ G.Adj u y) (huz : ¬ G.Adj u z) :
    update (update (update X z.1 z.2) y.1 y.2) u.1 u.2 ∈ F := by
  refine h.move _ (h.move_two hX hz hy hyz) u (bl_eq_empty.2 fun j hj ↦ ?_)
  by_cases e : j = y.1
  · subst e
    simp at hj
    exact huy hj
  rw [update_of_ne e] at hj
  by_cases e' : j = z.1
  · subst e'
    simp at hj
    exact huz hj
  rw [update_of_ne e'] at hj
  have := hu (mem_bl.2 hj)
  simp [e, e'] at this

end Closed

end ConstantTen
