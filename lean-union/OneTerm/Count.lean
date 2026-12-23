module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Pi

/-!
# Permutations with prescribed values
-/

public section

namespace OneTerm

open Finset

/-- At most `k!` permutations of `n` elements have prescribed values at `n - k` places. -/
theorem card_perm_le {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (g : α → α) :
    #{σ : Equiv.Perm α | ∀ a ∈ S, σ a = g a} ≤ (Fintype.card α - #S).factorial := by
  rcases ({σ : Equiv.Perm α | ∀ a ∈ S, σ a = g a} : Finset _).eq_empty_or_nonempty with h | ⟨τ, hτ⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  have hτ := (mem_filter_univ τ).mp hτ
  have hcard : Fintype.card {a // a ∉ S} = Fintype.card α - #S := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [← hcard, ← Fintype.card_perm, Fintype.card_congr (Equiv.Perm.subtypeEquivSubtypePerm _),
    Fintype.card_subtype]
  refine card_le_card_of_injOn (fun σ ↦ τ⁻¹ * σ) (fun σ hσ ↦ ?_) fun _ _ _ _ h ↦ mul_left_cancel h
  have hσ := (mem_filter_univ σ).mp hσ
  refine (mem_filter_univ _).mpr fun a ha ↦ ?_
  rw [Equiv.Perm.mul_apply, hσ a (not_not.mp ha), ← hτ a (not_not.mp ha),
    Equiv.Perm.inv_def, Equiv.symm_apply_apply]

end OneTerm
