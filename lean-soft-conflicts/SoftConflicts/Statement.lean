module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# The ring bound for soft conflicts: definitions and statement

There are `n` rows of `2 * d` labels; `(i, a)` is the label `a` of the row `i`, and two labels of
different rows are in conflict if they are adjacent in `G`. Edges inside a row play no role. A
choice `x` of one label from each row has the weight `(1 - u) ^ (number of conflicts)`. The
definitions use Mathlib only.
-/

namespace SoftConflicts

open Finset
open scoped Classical

variable {n d : ℕ}

/-- The number of conflicts in the choice `x`, one for each pair of rows whose labels conflict. -/
noncomputable def conflicts (G : SimpleGraph (Fin n × Fin (2 * d))) (x : Fin n → Fin (2 * d)) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ G.Adj (p.1, x p.1) (p.2, x p.2)}

/-- The sum of `(1 - u) ^ (number of conflicts)` over all choices of one label from each row. -/
noncomputable def total (G : SimpleGraph (Fin n × Fin (2 * d))) (u : ℝ) : ℝ :=
  ∑ x : Fin n → Fin (2 * d), (1 - u) ^ conflicts G x

/-- The value of `total` for the ring: `d ^ n * ((1 + s) ^ n + (1 - s) ^ n)` with
`s = √(1 - u)`. -/
noncomputable def ringTotal (n d : ℕ) (u : ℝ) : ℝ :=
  d ^ n * ((1 + √(1 - u)) ^ n + (1 - √(1 - u)) ^ n)

/-- A ring: `σ` arranges the rows in one cycle, and `p` splits every row into two halves of `d`
labels. The first half of every row is joined completely to the second half of the next row, and
there are no other edges between different rows. -/
def IsRing (G : SimpleGraph (Fin n × Fin (2 * d))) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (p : Fin n → (Fin (2 * d) ≃ Bool × Fin d)),
    (∀ i j, ∃ k : ℕ, σ^[k] i = j) ∧
    ∀ i j a b, i ≠ j ∧ G.Adj (i, a) (j, b) ↔
      (σ i = j ∧ (p i a).1 = true ∧ (p j b).1 = false) ∨
      (σ j = i ∧ (p j b).1 = true ∧ (p i a).1 = false)

/-- The ring bound up to `u₀`: if `n ≥ 3` and every label has at most `d` neighbours in other rows,
then `total G u` is at least the value of the ring for `0 ≤ u ≤ u₀`, and for `0 < u ≤ u₀` it is
equal to it exactly for the rings. -/
def RingBound (u₀ : ℝ) : Prop :=
  ∀ (n d : ℕ) (G : SimpleGraph (Fin n × Fin (2 * d))), 3 ≤ n → 1 ≤ d →
    (∀ v, {w | w.1 ≠ v.1 ∧ G.Adj v w}.ncard ≤ d) → ∀ u : ℝ, 0 ≤ u → u ≤ u₀ →
      ringTotal n d u ≤ total G u ∧ (0 < u → (total G u = ringTotal n d u ↔ IsRing G))

end SoftConflicts
