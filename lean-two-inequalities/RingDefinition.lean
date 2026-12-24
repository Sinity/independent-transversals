module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Rings of rows
-/

@[expose] public section

open Finset
open scoped Classical

variable {R : Type*} {L : R → Type*} [∀ r, Fintype (L r)]

/-- Without the labels of mass `0`, the rows `r 0, …, r (n - 1)` form a ring: every row is divided
into two halves of mass `1`, the second half of every row is in conflict with all of the first half
of the next row, and there are no other conflicts with labels of these rows. -/
def IsRing (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) {n : ℕ} (r : ZMod n → R) : Prop :=
  ∃ first : Set (Σ r, L r), (∀ k, ∑ a with ⟨r k, a⟩ ∈ first, m ⟨r k, a⟩ = 1) ∧
    ∀ k u v, u.1 = r k → v.1 ≠ u.1 → 0 < m u → 0 < m v →
      (G.Adj u v ↔ (u ∉ first ∧ v.1 = r (k + 1) ∧ v ∈ first) ∨
        (u ∈ first ∧ v.1 = r (k - 1) ∧ v ∉ first))
