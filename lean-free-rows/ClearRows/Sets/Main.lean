module

public import ClearRows.Sets.Basic
public import ClearRows.Systems.Components
import ClearRows.Sets.Certificate
import ClearRows.Sets.Data.Rows2Sets1
import ClearRows.Sets.Data.Rows3Sets1
import ClearRows.Sets.Data.Rows3Sets2
import ClearRows.Sets.Data.Rows4Sets1
import ClearRows.Sets.Data.Rows4Sets2
import ClearRows.Sets.Data.Rows4Sets3
import ClearRows.Sets.Data.Rows5Sets1
import ClearRows.Sets.Data.Rows5Sets2
import ClearRows.Sets.Data.Rows5Sets3
import ClearRows.Sets.Data.Rows5Sets4
import ClearRows.Sets.Union
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.IntervalCases

/-!
# The bound for components of at most five rows

* `bound_of_card_le`: the bound for at most five rows, by the certificates.
* `bound_of_components`: the bound if every connected component has at most five rows.
-/

@[expose] public section

namespace ClearRows.Sets

open Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The names of the rows do not matter. -/
lemma Bound.of_comp {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {w : I → V → ℝ} (e : J ≃ I) (h : Bound G (w ∘ e)) : Bound G w := fun m ↦ by
  simpa only [Fintype.card_congr e, mean_comp, clearRows_comp] using h m

/-- The certificates. -/
lemma bound_fin {n : ℕ} (hn : n ≤ 5) {w : Fin n → V → ℝ} (w0 : ∀ i u, 0 ≤ w i u)
    (w1 : ∀ i, ∑ u, w i u = 1) (half : Half G w) : Bound G w := by
  refine .of_lt w0 w1 fun m hm hmn ↦ ?_
  rw [Fintype.card_fin] at hmn ⊢
  interval_cases n <;> interval_cases m
  · exact le_mean_of_certificate Rows2Sets1.valid Rows2Sets1.check w0 w1 half
  · exact le_mean_of_certificate Rows3Sets1.valid Rows3Sets1.check w0 w1 half
  · exact le_mean_of_certificate Rows3Sets2.valid Rows3Sets2.check w0 w1 half
  · exact le_mean_of_certificate Rows4Sets1.valid Rows4Sets1.check w0 w1 half
  · exact le_mean_of_certificate Rows4Sets2.valid Rows4Sets2.check w0 w1 half
  · exact le_mean_of_certificate Rows4Sets3.valid Rows4Sets3.check w0 w1 half
  · exact le_mean_of_certificate Rows5Sets1.valid Rows5Sets1.check w0 w1 half
  · exact le_mean_of_certificate Rows5Sets2.valid Rows5Sets2.check w0 w1 half
  · exact le_mean_of_certificate Rows5Sets3.valid Rows5Sets3.check w0 w1 half
  · exact le_mean_of_certificate Rows5Sets4.valid Rows5Sets4.check w0 w1 half

/-- **The bound for at most five rows.** -/
theorem bound_of_card_le {I : Type*} [Fintype I] [DecidableEq I] (h : Fintype.card I ≤ 5)
    {w : I → V → ℝ} (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1) (half : Half G w) :
    Bound G w :=
  .of_comp (Fintype.equivFin I).symm
    (bound_fin h (fun _ ↦ w0 _) (fun _ ↦ w1 _) (half.comp w0 (Equiv.injective _)))

/-- **The bound for connected components of at most five rows.** -/
theorem bound_of_components {I : Type*} [Fintype I] [DecidableEq I] {w : I → V → ℝ}
    (w0 : ∀ i u, 0 ≤ w i u) (w1 : ∀ i, ∑ u, w i u = 1) (half : Half G w)
    (small : ∀ c : (rowGraph G w).ConnectedComponent, c.supp.ncard ≤ 5) : Bound G w :=
  of_components (Q := fun _ _ _ w ↦ Bound G w) (fun _ _ _ _ h ↦ bound_of_card_le h)
    (fun _ _ _ _ _ _ e _ ↦ .of_comp e) (fun _ _ _ _ _ _ _ w0 ↦ .sum w0) w0 w1 half small

end ClearRows.Sets
