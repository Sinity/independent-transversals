module

public import WeakLinks.Basic
import WeakLinks.Reduction
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Blocks with weak links between them

The bound in `Reduction` has an error for every block. We leave out the blocks without rows, so that
there are at most as many blocks as rows.
-/

public section

namespace WeakLinks

open Finset Real
open scoped Classical

variable {R B B' : Type} [Fintype R] {d : ℕ} {G : SimpleGraph (R × Fin (2 * d))}
  {b : R → B} {b' : R → B'} {F F' t : ℝ}

/-- The choices for the same rows with another name of the block. -/
private def rename {β : B} {β' : B'} (h : ∀ r, b' r = β' ↔ b r = β) :
    ({r // b' r = β'} → Fin (2 * d)) ≃ ({r // b r = β} → Fin (2 * d)) :=
  Equiv.arrowCongr (Equiv.subtypeEquivRight h) (Equiv.refl _)

private theorem IsBlockLaw.rename {β : B} {β' : B'} (h : ∀ r, b' r = β' ↔ b r = β)
    {ν : ({r // b r = β} → Fin (2 * d)) → ℝ} (hν : IsBlockLaw G b F t β ν) (hF : F ≤ F') :
    IsBlockLaw G b' F' t β' fun y ↦ ν (rename h y) where
  nonneg y := hν.nonneg _
  sum_eq := (Equiv.sum_comp (WeakLinks.rename h) ν).trans hν.sum_eq
  marginal r v := (Equiv.sum_comp (WeakLinks.rename h) fun x ↦
    if x ⟨r.1, (h r.1).mp r.2⟩ = v then ν x else 0).trans (hν.marginal ⟨r.1, (h r.1).mp r.2⟩ v)
  density y := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight h)]
    exact (hν.density _).trans hF
  conflict y hy r s hrs hadj := hν.conflict _ hy ⟨r.1, (h r.1).mp r.2⟩ ⟨s.1, (h s.1).mp s.2⟩
    (fun e ↦ hrs (Subtype.ext (Subtype.mk.inj e))) hadj

/-- **Blocks with weak links between them.** -/
theorem weakBound : WeakBound := by
  intro k F ε hε
  obtain ⟨δ, hδ, main⟩ := exists_exp_le_count k (le_max_right F 1) hε
  refine ⟨δ, hδ, fun R B _ _ d G b ν hd hdeg hcard hlight hν ↦ ?_⟩
  -- The same bound with other names for the blocks that have rows.
  have key : ∀ (B' : Type) [Fintype B'] (b' : R → B') (g : B' → B), Function.Injective g →
      (∀ r, g (b' r) = b r) → Fintype.card B' ≤ Fintype.card R →
      exp (∑ β, ∑ x, negMulLog (ν β x)
        - (1 - log 2) * ∑ r, ∑ v, 1 / (2 * d) * (outside G b (r, v) / d : ℝ)
        - ε * Fintype.card R) ≤ count G := by
    intro B' _ b' g hg hgb hB'
    have hb : ∀ β r, b' r = β ↔ b r = g β := fun β r ↦
      ⟨fun h ↦ h ▸ (hgb r).symm, fun h ↦ hg ((hgb r).trans h)⟩
    have hb' : ∀ r s, b' r = b' s ↔ b r = b s := fun r s ↦ by rw [hb, hgb]
    have h1 := main R B' d G b' (fun β y ↦ ν (g β) (rename (hb β) y)) hd hdeg
      (fun β ↦ (Fintype.card_congr (Equiv.subtypeEquivRight (hb β))).trans_le (hcard (g β)))
      (fun r s hrs ↦ hlight r s fun h ↦ hrs ((hb' r s).mpr h))
      fun β ↦ (hν (g β)).rename (hb β) (le_max_left F 1)
    refine le_trans (exp_le_exp.mpr ?_) h1
    have h2 : ∀ v, outside G b' v = outside G b v := fun v ↦ by
      unfold outside
      simp only [ne_eq, hb']
    have h3 : ∑ β, ∑ y, negMulLog (ν (g β) (rename (hb β) y)) = ∑ β, ∑ x, negMulLog (ν β x) := by
      refine Fintype.sum_of_injective g hg _ _ (fun β hβ ↦ ?_)
        fun β ↦ Equiv.sum_comp (rename (hb β)) fun x ↦ negMulLog (ν (g β) x)
      have : IsEmpty {r // b r = β} := ⟨fun r ↦ hβ ⟨b' r.1, (hgb r.1).trans r.2⟩⟩
      have h4 := (hν β).sum_eq
      rw [Fintype.sum_unique] at h4 ⊢
      rw [h4, negMulLog_one]
    have h4 : (Fintype.card B' : ℝ) ≤ Fintype.card R := Nat.cast_le.mpr hB'
    simp only [h2]
    rw [h3]
    linarith [mul_le_mul_of_nonneg_left h4 hε.le]
  exact key (Set.range b) (fun r ↦ ⟨b r, r, rfl⟩) Subtype.val Subtype.val_injective (fun _ ↦ rfl)
    (Fintype.card_range_le b)

end WeakLinks
