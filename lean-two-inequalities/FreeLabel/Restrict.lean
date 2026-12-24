module

public import FreeLabel.Choices
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Fewer rows

The count for the rows of `A` is the count for the system in which the other rows are removed.
-/

@[expose] public section

namespace FreeLabel

open Finset Function
open scoped Classical

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ} {z : R → ℝ} {A : Finset R}

/-- The labels in the rows of `A`. -/
def inner (L : R → Type*) (A : Finset R) (v : Σ r : {r // r ∈ A}, L r) : Σ r, L r := ⟨v.1, v.2⟩

theorem count_map (B : Finset {r // r ∈ A}) : count G m z (B.map (Embedding.subtype _)) =
    count (L := fun r : {r // r ∈ A} ↦ L r) (G.comap (inner L A)) (m ∘ inner L A)
      (fun r ↦ z r) B := by
  have hB : ∀ r ∉ A, r ∉ B.map (Embedding.subtype _) := by
    intro r hr h
    obtain ⟨s, -, rfl⟩ := mem_map.mp h
    exact hr s.2
  simp only [count, total, mul_one]
  rw [← sum_subset (subset_univ {x : ∀ r, Option (L r) | ∀ r ∉ A, x r = none}) fun x _ hx ↦ by
    simp only [mem_filter, mem_univ, true_and, not_forall] at hx
    obtain ⟨r, hr, hx⟩ := hx
    rw [prod_factor_eq_zero (hB r hr) hx]
    exact ite_self 0]
  refine sum_nbij' (fun x r ↦ x r) (fun y r ↦ if h : r ∈ A then y ⟨r, h⟩ else none)
    (by simp) (fun y _ ↦ by simp +contextual) ?_ ?_ ?_
  · intro x hx
    ext1 r
    by_cases hr : r ∈ A
    · simp [hr]
    · simpa [hr] using ((mem_filter.mp hx).2 r hr).symm
  · intro y _
    ext1 r
    simp [r.2]
  · intro x hx
    have hxA := (mem_filter.mp hx).2
    have h1 : Compatible G x ↔ Compatible (L := fun r : {r // r ∈ A} ↦ L r)
        (G.comap (inner L A)) fun r ↦ x r := by
      constructor
      · intro h r s hrs a ha b hb
        exact h r s (fun e ↦ hrs (Subtype.ext e)) a ha b hb
      · intro h r s hrs a ha b hb
        have hr : r ∈ A := by
          by_contra hr
          simp [hxA r hr] at ha
        have hs : s ∈ A := by
          by_contra hs
          simp [hxA s hs] at hb
        exact h ⟨r, hr⟩ ⟨s, hs⟩ (fun e ↦ hrs (congrArg Subtype.val e)) a ha b hb
    have h2 : ∏ r, factor m z (B.map (Embedding.subtype _)) r (x r) = ∏ r : {r // r ∈ A},
        factor (L := fun r : {r // r ∈ A} ↦ L r) (m ∘ inner L A) (fun r ↦ z r) B r (x r) := by
      rw [← prod_subset (subset_univ A) fun r _ hr ↦ by
        rw [hxA r hr, factor, ite_eq_right (hB r hr)],
        prod_subtype A (p := fun r ↦ r ∈ A) (by simp)]
      refine prod_congr rfl fun r _ ↦ ?_
      cases x r <;> simp [factor, inner]
    simp only [h1, h2]

theorem sum_conflict_inner (hm : ∀ v, 0 ≤ m v) (v : Σ r : {r // r ∈ A}, L r) :
    ∑ u, conflict (L := fun r : {r // r ∈ A} ↦ L r) (G.comap (inner L A)) v u *
      (m ∘ inner L A) u ≤ ∑ u, conflict G (inner L A v) u * m u := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun r _ _ ↦
    sum_nonneg fun b _ ↦ mul_nonneg (conflict_nonneg _ _) (hm _))
  rw [sum_subtype A (p := fun r ↦ r ∈ A) (by simp)]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun b _ ↦ ?_
  have : r ≠ v.1 ↔ (r : R) ≠ v.1 := not_congr Subtype.ext_iff
  simp only [conflict, inner, this, SimpleGraph.comap_adj, Function.comp_apply]
  congr

end FreeLabel
