module

public import DenseLinks.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import DenseLinks.Forest
import DenseLinks.Graph
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rows joined by dense links

If contracting the dense links leaves a forest of rows, then a graph with `n` rows of `2d`
labels and maximum degree at most `d` has at least `2dⁿ` independent transversals.
-/

public section

namespace DenseLinks

open Finset

variable {R : Type*} [Fintype R] {L : R → Type*}

/-- **Rows joined by dense links.** Let every row have `2d` labels and every label
at most `d` neighbours in the other rows. Let `D` be a graph of dense links between rows, and
`T` a forest on its components such that every edge of `G` between two components runs along an
edge of `T`. Then there are at least `2dⁿ` independent transversals. -/
theorem two_mul_pow_le_count [Nonempty R] (d : ℕ) (hL : ∀ r, Nat.card (L r) = 2 * d)
    (G : SimpleGraph (Σ r, L r)) (hdeg : ∀ v, crossDegree G v ≤ d)
    (D : SimpleGraph R) (hD : D ≤ denseLinks G d)
    (T : SimpleGraph D.ConnectedComponent) (hT : T.IsAcyclic)
    (hlinks : ∀ u v, G.Adj u v → D.connectedComponentMk u.1 ≠ D.connectedComponentMk v.1 →
      T.Adj (D.connectedComponentMk u.1) (D.connectedComponentMk v.1)) :
    2 * d ^ Fintype.card R ≤ count G := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [zero_pow Fintype.card_ne_zero, mul_zero]
    exact Nat.zero_le _
  have hfin : ∀ r, Finite (L r) := fun r ↦ Nat.finite_of_card_ne_zero (by rw [hL]; lia)
  let e : ∀ r, Fin (2 * d) ≃ L r := fun r ↦ (Finite.equivFinOfCardEq (hL r)).symm
  let G' := toMeasured hd e G hdeg
  have hstep : ∀ r s, D.Adj r s →
      r ≠ s ∧ D.connectedComponentMk r = D.connectedComponentMk s ∧ G'.Dense r s := by
    intro r s hrs
    obtain ⟨hne, x, y, hxy, hx, hy⟩ := hD hrs
    have hxy' : (d : ℝ) ≤ x + y := by exact_mod_cast hxy
    refine ⟨hne, SimpleGraph.ConnectedComponent.sound hrs.reachable,
      x / (2 * d), y / (2 * d), ?_, fun v _ ↦ ?_, fun w _ ↦ ?_⟩
    · rw [← add_div, le_div_iff₀ (by positivity)]
      linarith
    · rw [nbrMass_toMeasured hd e G hdeg hne]
      gcongr
      exact hx _
    · rw [nbrMass_toMeasured hd e G hdeg hne.symm]
      gcongr
      exact hy _
  have hgood : G'.GoodUpTo (Fintype.card R - 1) := by
    refine (G'.hasLaw_of_forest hT D.connectedComponentMk ?_ fun r s hrs ↦ ?_).goodUpTo
    · rintro r s ⟨v, w, -, -, -, h⟩ hne
      exact hlinks _ _ h hne
    · have hreach := SimpleGraph.ConnectedComponent.exact hrs
      rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
      exact Relation.ReflTransGen.mono hstep _ _ hreach
  exact two_mul_pow_le_count_of_goodUpTo hd e G hdeg hgood

end DenseLinks
