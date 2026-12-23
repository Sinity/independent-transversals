module

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# An orientation

`exists_orientation`: for two involutions `f` and `t` without fixed points there is a set that has
exactly one of `h` and `f h` for every `h` and is closed under `t ∘ f`. If `f` exchanges the two
halves of a row and `t` goes from a half to the half in conflict with it, this gives a direction to
every ring.
-/

@[expose] public section

namespace ClearSets

open Equiv Function

variable {H : Type*} {f t : H → H}

/-- Two involutions without fixed points have a common orientation. -/
theorem exists_orientation (hf : Involutive f) (ht : Involutive t) (f0 : ∀ h, f h ≠ h)
    (t0 : ∀ h, t h ≠ h) : ∃ O : Set H, (∀ h, f h ∈ O ↔ h ∉ O) ∧ ∀ h ∈ O, t (f h) ∈ O := by
  let F : Perm H := hf.toPerm
  let r : Perm H := ht.toPerm * F
  have hF (h : H) : F h = f h := rfl
  have hr (h : H) : r h = t (f h) := rfl
  have semi : SemiconjBy F r r⁻¹ := by
    rw [SemiconjBy, eq_inv_mul_iff_mul_eq]
    ext h
    simp only [Perm.mul_apply, hF, hr, hf (t (f h)), ht (f h)]
  have flip (k : ℤ) (h : H) : f ((r ^ k) h) = (r ^ (-k)) (f h) := by
    have h1 := congrArg (fun g : Perm H ↦ g h) (semi.zpow_right k)
    simpa only [Perm.mul_apply, hF, inv_zpow'] using h1
  -- `h` and `f h` are in different cycles of `t ∘ f`.
  have ne (h : H) : ¬ r.SameCycle h (f h) := by
    rintro ⟨k, hk⟩
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · refine f0 ((r ^ l) h) ?_
      rw [flip, ← hk, ← Perm.mul_apply, ← zpow_add]
      congr 2
      omega
    · refine t0 (f ((r ^ l) h)) ?_
      rw [← hr, flip, ← hk, ← Perm.mul_apply, ← Perm.mul_apply, ← zpow_add, ← zpow_one_add]
      congr 2
      omega
  let q (h : H) : Quotient (Perm.SameCycle.setoid r) := Quotient.mk _ h
  have q1 (h : H) : q (r h) = q h := Quotient.sound (Perm.sameCycle_apply_left.mpr (.refl r h))
  let _ := IsWellOrder.linearOrder (WellOrderingRel (α := Quotient (Perm.SameCycle.setoid r)))
  refine ⟨{h | q h < q (f h)}, fun h ↦ ?_, fun h hh ↦ ?_⟩
  · have h1 : q h ≠ q (f h) := fun h1 ↦ ne h (Quotient.exact h1)
    simp only [Set.mem_ofPred_eq, hf h, not_lt]
    exact ⟨le_of_lt, fun h2 ↦ h2.lt_of_ne h1.symm⟩
  · have h1 : q (f (r h)) = q (f h) := by
      have h2 : r (f (r h)) = f h := by rw [hr, hf, hr, ht]
      rw [← h2, q1]
    change q (r h) < q (f (r h))
    rwa [q1, h1]

end ClearSets
