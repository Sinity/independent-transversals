import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sums over sets with distinct places

The sets on which a map `p` is injective, summed according to their image.
-/

open Finset

namespace Ring

variable {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℕ) (w : V → ℝ)

open scoped Classical in
/-- The sets with distinct places and image `A`. -/
lemma sum_image_eq (A : Finset ℕ) :
    ∑ s ∈ univ.filter fun s : Finset V ↦ Set.InjOn p (s : Set V) ∧ s.image p = A, ∏ x ∈ s, w x =
      ∏ j ∈ A, ∑ x with p x = j, w x := by
  rw [prod_sum]
  symm
  refine sum_bij (fun f _ ↦ A.attach.image fun j ↦ f j.1 j.2) ?_ ?_ ?_ ?_
  · intro f hf
    have h (j) (hj : j ∈ A) : p (f j hj) = j := by simpa using mem_pi.mp hf j hj
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro x hx y hy hxy
      simp only [coe_image, Set.mem_image, mem_coe, mem_attach, true_and, Subtype.exists] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      rw [h, h] at hxy
      subst hxy
      rfl
    · ext j
      simp only [mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        rwa [h]
      · exact fun hj ↦ ⟨_, ⟨j, hj, rfl⟩, h j hj⟩
  · intro f hf g hg e
    have h (j) (hj : j ∈ A) : p (f j hj) = j := by simpa using mem_pi.mp hf j hj
    have h' (j) (hj : j ∈ A) : p (g j hj) = j := by simpa using mem_pi.mp hg j hj
    funext j hj
    have : f j hj ∈ A.attach.image fun j ↦ g j.1 j.2 := by
      rw [← e]
      exact mem_image.mpr ⟨⟨j, hj⟩, mem_attach _ _, rfl⟩
    simp only [mem_image, mem_attach, true_and, Subtype.exists] at this
    obtain ⟨i, hi, hg'⟩ := this
    have hij : i = j := by rw [← h' i hi, hg', h]
    subst hij
    exact hg'.symm
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    obtain ⟨h1, rfl⟩ := hs
    choose f hf using fun j (hj : j ∈ s.image p) ↦ mem_image.mp hj
    refine ⟨f, mem_pi.mpr fun j hj ↦ by simpa using (hf j hj).2, ?_⟩
    ext x
    simp only [mem_image, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (hf j _).1
    · intro hx
      have h2 := hf _ (mem_image_of_mem p hx)
      exact ⟨p x, ⟨x, hx, rfl⟩, h1 h2.1 hx h2.2⟩
  · intro f hf
    have h (j) (hj : j ∈ A) : p (f j hj) = j := by simpa using mem_pi.mp hf j hj
    rw [prod_image]
    intro i _ j _ e
    exact Subtype.ext (by rw [← h i.1 i.2, ← h j.1 j.2]; exact congrArg p e)

open scoped Classical in
/-- If all places in the family `F` have mass `t`, a legal sum becomes a sum over the places. -/
lemma sum_places (F : Finset (Finset ℕ)) (S : Finset (Finset V)) (t : ℝ)
    (hS : ∀ s, s ∈ S ↔ Set.InjOn p (s : Set V) ∧ s.image p ∈ F)
    (ht : ∀ A ∈ F, ∀ j ∈ A, ∑ x with p x = j, w x = t) :
    ∑ s ∈ S, ∏ x ∈ s, w x = ∑ A ∈ F, t ^ #A := by
  rw [← sum_fiberwise_of_maps_to (t := F) (g := fun s ↦ s.image p) fun s hs ↦ ((hS s).mp hs).2]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [← prod_const, ← prod_congr rfl (ht A hA), ← sum_image_eq]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp only [mem_filter, mem_univ, true_and, hS]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨⟨h1, hA⟩, rfl⟩

end Ring
