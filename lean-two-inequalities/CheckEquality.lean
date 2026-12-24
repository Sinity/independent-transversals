module

public import Definitions
public import RingDefinition
import Check
import TwoInequalities.EqualitySystems

/-!
# Equality for four rows

The last part of Theorem 2.1 of the paper "Two inequalities for counting independent transversals".
The definitions are in `Definitions.lean` and `RingDefinition.lean`.
-/

public section

open Finset
open scoped Classical

universe u v

/-- Theorem 2.1, the systems with equality for four rows. Without the labels of mass `0` they are a
ring of four rows, two pairs of rows with link mass `2`, or a ring of three rows and a row without
conflicts. -/
theorem equality_four_rows_systems {R : Type u} {L : R → Type v} [Fintype R] [∀ r, Fintype (L r)]
    (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (hG : IsSystem G m)
    (four : Fintype.card R = 4) : ∑ r, 1 / count G m 0 (univ.erase r) = 1 ↔
      (∃ r : ZMod 4 → R, Function.Injective r ∧ IsRing G m r) ∨
      (∃ a b c d, [a, b, c, d].Nodup ∧ linkMass G m a b = 2 ∧ linkMass G m c d = 2) ∨
      ∃ r : ZMod 3 → R, Function.Injective r ∧ IsRing G m r ∧ ∃ d, (∀ k, r k ≠ d) ∧
        ∀ u v, u.1 = d → v.1 ≠ d → 0 < m u → 0 < m v → ¬ G.Adj u v := by
  simpa only [count_eq_count, linkMass_eq] using
    TwoInequalities.sum_eq_one_iff_systems four hG.nonneg hG.rows hG.load

#print axioms equality_four_rows_systems
