module

public import ClearRows.Systems.Conflicts
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Systems with small components

Two rows are adjacent in `rowGraph G w` if some label of the one is in conflict with some label of
the other.

* `of_components`: a property of systems of rows that holds for at most five rows, and that passes
  to unions without conflicts between the parts, holds if every connected component has at most five
  rows.
-/

@[expose] public section

namespace ClearRows

open Finset

universe u

variable {V : Type*} (G : SimpleGraph V)

/-- Two rows are adjacent if some label of the one is in conflict with some label of the other.
Only labels of positive weight count. -/
def rowGraph {I : Type*} (w : I → V → ℝ) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ u v, w i u ≠ 0 ∧ w j v ≠ 0 ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨h, u, v, hu, hv, huv⟩ ↦ ⟨h.symm, v, u, hv, hu, huv.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {G} [DecidableRel G.Adj] [Fintype V]
  {Q : ∀ (I : Type u) [Fintype I] [DecidableEq I], (I → V → ℝ) → Prop}
  (small : ∀ (I : Type u) [Fintype I] [DecidableEq I] (w : I → V → ℝ), Fintype.card I ≤ 5 →
    (∀ i u, 0 ≤ w i u) → (∀ i, ∑ u, w i u = 1) → Half G w → Q I w)
  (comp : ∀ (I J : Type u) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (e : J ≃ I)
    (w : I → V → ℝ), Q J (w ∘ e) → Q I w)
  (union : ∀ (I J : Type u) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (w : I ⊕ J → V → ℝ), (∀ i u, 0 ≤ w i u) →
    (∀ i j u v, w (.inl i) u ≠ 0 → w (.inr j) v ≠ 0 → ¬ G.Adj u v) →
    Q I (fun i ↦ w (.inl i)) → Q J (fun j ↦ w (.inr j)) → Q (I ⊕ J) w)

include small comp union

/-- The rows fall into parts of at most five rows without conflicts between different parts. -/
lemma of_parts {I : Type u} {K : Type*} [Fintype I] [DecidableEq I] [DecidableEq K] (κ : I → K)
    (le : ∀ k, #{i | κ i = k} ≤ 5) {w : I → V → ℝ} (w0 : ∀ i u, 0 ≤ w i u)
    (w1 : ∀ i, ∑ u, w i u = 1) (half : Half G w)
    (apart : ∀ i j u v, κ i ≠ κ j → w i u ≠ 0 → w j v ≠ 0 → ¬ G.Adj u v) : Q I w := by
  induction h : Fintype.card I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    subst h
    rcases isEmpty_or_nonempty I with hI | ⟨⟨a⟩⟩
    · exact small I w (by simp) w0 w1 half
    have h1 : Q {i // κ i = κ a} fun i ↦ w i := by
      refine small _ _ ?_ (fun i ↦ w0 i) (fun i ↦ w1 i) (half.comp w0 Subtype.val_injective)
      rw [Fintype.card_subtype]
      exact le _
    have h2 : Q {i // ¬ κ i = κ a} fun i ↦ w i := by
      have lt : Fintype.card {i // ¬ κ i = κ a} < Fintype.card I :=
        Fintype.card_subtype_lt (x := a) (by simp)
      have le' (k : K) : #{i : {i // ¬ κ i = κ a} | κ i = k} ≤ 5 :=
        (card_le_card_of_injOn Subtype.val (fun i hi ↦ by simpa using hi)
          Subtype.val_injective.injOn).trans (le k)
      exact ih _ lt (I := {i // ¬ κ i = κ a}) (fun i ↦ κ i) le' (fun i ↦ w0 i) (fun i ↦ w1 i)
        (half.comp w0 Subtype.val_injective) (fun i j ↦ apart i j) rfl
    exact comp _ _ (Equiv.sumCompl fun i ↦ κ i = κ a) w (union _ _ _ (fun _ ↦ w0 _)
      (fun i j u v ↦ apart i j u v (by rw [i.2]; exact Ne.symm j.2)) h1 h2)

/-- **Connected components of at most five rows.** -/
theorem of_components {I : Type u} [Fintype I] [DecidableEq I] {w : I → V → ℝ}
    (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1) (half : Half G w)
    (le : ∀ c : (rowGraph G w).ConnectedComponent, c.supp.ncard ≤ 5) : Q I w := by
  classical
  refine of_parts small comp union (rowGraph G w).connectedComponentMk (fun c ↦ ?_) w0 w1 half
    fun i j u v hij hu hv huv ↦ hij ?_
  · refine le_of_eq_of_le ?_ (le c)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  · by_cases h : i = j
    · rw [h]
    · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨h, u, v, hu, hv, huv⟩)

end ClearRows
