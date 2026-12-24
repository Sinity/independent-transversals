module

public import FreeLabel.Choices
import Mathlib.Tactic

/-!
# Two sets of rows without conflicts between them

The choices in `B` and in `B'` are independent, if no label in a row of `B` is in conflict with a
label in a row of `B'`.
-/

@[expose] public section

namespace FreeLabel

open Finset Function
open scoped Classical

variable {R : Type*} {L : R → Type*}

/-- The part of a choice in the rows of `B`. -/
noncomputable def keep (B : Finset R) (x : ∀ r, Option (L r)) (r : R) : Option (L r) :=
  if r ∈ B then x r else none

theorem keep_eq_self {B : Finset R} {x : ∀ r, Option (L r)} (hx : ∀ r ∉ B, x r = none) :
    keep B x = x := by
  funext r
  unfold keep
  split_ifs with h
  exacts [rfl, (hx r h).symm]

theorem keep_update_of_notMem {B : Finset R} {j : R} (hj : j ∉ B) (x : ∀ r, Option (L r))
    (o : Option (L j)) : keep B (update x j o) = keep B x := by
  funext r
  by_cases hr : r = j
  · subst hr
    simp [keep, hj]
  · simp [keep, hr]

theorem keep_insert_update {B : Finset R} {j : R} (x : ∀ r, Option (L r)) (o : Option (L j)) :
    keep (insert j B) (update x j o) = update (keep B x) j o := by
  funext r
  by_cases hr : r = j
  · subst hr
    simp [keep]
  · simp [keep, hr]

/-- A label is free if it is free for both parts of the choice. -/
theorem free_iff_keep {G : SimpleGraph (Σ r, L r)} {B B' : Finset R} {x : ∀ r, Option (L r)}
    (hx : ∀ r ∉ B ∪ B', x r = none) (v : Σ r, L r) :
    Free G x v ↔ Free G (keep B x) v ∧ Free G (keep B' x) v := by
  constructor
  · intro h
    constructor <;>
    · intro s hs b hb
      refine h s hs b ?_
      unfold keep at hb
      split_ifs at hb
      · exact hb
      · simp at hb
  · rintro ⟨h, h'⟩ s hs b hb
    by_cases hsB : s ∈ B
    · exact h s hs b (by simpa [keep, hsB] using hb)
    by_cases hsB' : s ∈ B'
    · exact h' s hs b (by simpa [keep, hsB'] using hb)
    rw [hx s (by simp [hsB, hsB'])] at hb
    simp at hb

variable [Fintype R] [∀ r, Fintype (L r)] {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}
  {z : R → ℝ} {A B B' : Finset R}

theorem total_empty (f : (∀ r, Option (L r)) → ℝ) : total G m z ∅ f = f fun _ ↦ none := by
  rw [total_congr (g := fun _ ↦ f (fun _ ↦ none) * 1) fun x hx ↦ by
    rw [mul_one, show x = fun _ ↦ none from funext fun r ↦ hx r (notMem_empty r)]]
  rw [total_const_mul, ← count, count_empty, mul_one]

/-- First sum over the choices in `B'`, then over the choices in `B`. -/
theorem total_union (hd : Disjoint B B')
    (h : ∀ r ∈ B, ∀ s ∈ B', ∀ a b, ¬ G.Adj ⟨s, b⟩ ⟨r, a⟩)
    (Φ : (∀ r, Option (L r)) → (∀ r, Option (L r)) → ℝ) :
    total G m z (B ∪ B') (fun x ↦ Φ (keep B x) (keep B' x)) =
      total G m z B fun x ↦ total G m z B' (Φ x) := by
  induction B' using Finset.induction_on generalizing Φ with
  | empty =>
    simp only [total_empty, union_empty]
    refine total_congr fun x hx ↦ ?_
    rw [keep_eq_self hx]
    congr 1
  | insert j S hj ih =>
    have hjB : j ∉ B := fun hjB ↦ disjoint_left.mp hd hjB (mem_insert_self j S)
    have hd' : Disjoint B S := hd.mono_right (subset_insert j S)
    have ih' := ih hd' fun r hr s hs ↦ h r hr s (mem_insert_of_mem hs)
    have e1 : (B ∪ insert j S).erase j = B ∪ S := by
      rw [union_insert, erase_insert (by simp [hjB, hj])]
    rw [total_eq (j := j) (by simp), e1]
    simp only [total_eq (mem_insert_self j S), erase_insert hj, total_add, total_const_mul,
      total_sum, keep_update_of_notMem hjB, keep_insert_update]
    congr 1
    · rw [ih' fun x y ↦ Φ x (update y j none)]
    · refine sum_congr rfl fun a _ ↦ ?_
      rw [← ih' fun x y ↦ if Free G y ⟨j, a⟩ then Φ x (update y j (some a)) else 0]
      congr 1
      refine total_congr fun x hx ↦ ?_
      have h1 : Free G (keep B x) ⟨j, a⟩ := by
        intro s hs b hb
        by_cases hsB : s ∈ B
        · exact h s hsB j (mem_insert_self j S) b a
        · simp [keep, hsB] at hb
      simp only [free_iff_keep hx, h1, true_and]

end FreeLabel
