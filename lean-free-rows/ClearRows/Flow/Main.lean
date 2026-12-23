module

public import ClearRows.Flow.System
public import ClearRows.Systems.Components
import ClearRows.Flow.Certificate
import ClearRows.Flow.Data.Rows2
import ClearRows.Flow.Data.Rows3
import ClearRows.Flow.Data.Rows4
import ClearRows.Flow.Data.Rows5
import ClearRows.Flow.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The inequality (D) for components of at most five rows

* `ineqD_of_card_le`: (D) for at most five rows, by the certificates.
* `ineqD_of_components`: (D) if every connected component has at most five rows.
-/

@[expose] public section

namespace ClearRows.Flow

open Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The certificates for the rows `0, …, n - 1`. -/
lemma ineqD_fin {n : ℕ} (hn : n ≤ 5) {w : Fin n → V → ℝ} (w0 : ∀ i u, 0 ≤ w i u)
    (w1 : ∀ i, ∑ u, w i u = 1) (half : Half G w) : IneqD n (genPoly G w) := by
  have one (h : ∀ i j : Fin n, i = j) : genPoly G w = 1 := by
    have h (x : Fin n → V) : conflicts G x = 0 :=
      conflicts_eq_zero.mpr fun i j ↦ by simp [h i j]
    simp only [genPoly, h, pow_zero, mul_one, ← map_sum, sum_prob w1, map_one]
  interval_cases n
  · simp [one (by decide), IneqD]
  · simp [one (by decide), IneqD]
  · exact ineqD_of_certificate G rfl Rows2.valid Rows2.check w0 w1 half
  · exact ineqD_of_certificate G rfl Rows3.valid Rows3.check w0 w1 half
  · exact ineqD_of_certificate G rfl Rows4.valid Rows4.check w0 w1 half
  · exact ineqD_of_certificate G rfl Rows5.valid Rows5.check w0 w1 half

/-- **(D) for at most five rows.** -/
theorem ineqD_of_card_le {I : Type*} [Fintype I] [DecidableEq I] (h : Fintype.card I ≤ 5)
    {w : I → V → ℝ} (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1) (half : Half G w) :
    IneqD (Fintype.card I) (genPoly G w) := by
  rw [← genPoly_comp G w (Fintype.equivFin I).symm]
  exact ineqD_fin h (fun i ↦ w0 _) (fun i ↦ w1 _) (half.comp w0 (Equiv.injective _))

/-- **(D) for connected components of at most five rows.** -/
theorem ineqD_of_components {I : Type*} [Fintype I] [DecidableEq I] {w : I → V → ℝ}
    (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1) (half : Half G w)
    (small : ∀ c : (rowGraph G w).ConnectedComponent, c.supp.ncard ≤ 5) :
    IneqD (Fintype.card I) (genPoly G w) :=
  of_components (Q := fun I _ _ w ↦ IneqD (Fintype.card I) (genPoly G w))
    (fun _ _ _ _ h ↦ ineqD_of_card_le h)
    (fun _ _ _ _ _ _ e w h ↦ by rwa [genPoly_comp, Fintype.card_congr e] at h)
    (fun _ _ _ _ _ _ _ w0 ↦ ineqD_union G w0) w0 w1 half small

end ClearRows.Flow
