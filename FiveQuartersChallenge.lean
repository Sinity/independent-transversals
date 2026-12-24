module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat

/-! The statements of `CheckFiveQuarters.lean` without proofs, for Comparator. -/

@[expose] public section

namespace CheckFiveQuarters

open Finset
open scoped Classical

/-- For every `n ≥ 3` there is a graph of maximum degree at most `2` with exactly
`5 / 4 * 2 ^ (n + 1)` independent transversals. -/
theorem exists_five_quarters (n : ℕ) (hn : 3 ≤ n) : ∃ G : SimpleGraph (Fin n × Fin 4),
    (∀ p, #{q | G.Adj p q} ≤ 2) ∧
      (#{x : Fin n → Fin 4 | ∀ i j, i ≠ j → ¬ G.Adj (i, x i) (j, x j)} : ℚ) =
        5 / 4 * 2 ^ (n + 1) := by
  sorry

end CheckFiveQuarters
