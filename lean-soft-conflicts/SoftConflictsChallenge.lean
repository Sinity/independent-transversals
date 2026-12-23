module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-!
# The ring bound for soft conflicts: the statements

There are `n` rows of `2 * d` labels, and one label is chosen from every row. The definitions below
use Mathlib only.

* `ring_bound`: labels are in conflict if they are adjacent in a graph, and a choice has the weight
  `(1 - u) ^ (number of conflicts)`.
* `log_bound`: a stronger inequality, for conflicts with values in `[0, 1]`.
-/

namespace SoftConflictsCheck

open Finset
open scoped Classical

variable {n d : ℕ}

/-! ### Graphs -/

/-- The number of conflicts in the choice `x`, one for each pair of rows whose labels conflict. -/
noncomputable def conflicts (G : SimpleGraph (Fin n × Fin (2 * d))) (x : Fin n → Fin (2 * d)) : ℕ :=
  #{p : Fin n × Fin n | p.1 < p.2 ∧ G.Adj (p.1, x p.1) (p.2, x p.2)}

/-- The sum of `(1 - u) ^ (number of conflicts)` over all choices of one label from each row. -/
noncomputable def total (G : SimpleGraph (Fin n × Fin (2 * d))) (u : ℝ) : ℝ :=
  ∑ x : Fin n → Fin (2 * d), (1 - u) ^ conflicts G x

/-- A ring: `σ` arranges the rows in one cycle, and `p` splits every row into two halves of `d`
labels. The first half of every row is joined completely to the second half of the next row, and
there are no other edges between different rows. -/
def IsRing (G : SimpleGraph (Fin n × Fin (2 * d))) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (p : Fin n → (Fin (2 * d) ≃ Bool × Fin d)),
    (∀ i j, ∃ k : ℕ, σ^[k] i = j) ∧
    ∀ i j a b, i ≠ j ∧ G.Adj (i, a) (j, b) ↔
      (σ i = j ∧ (p i a).1 = true ∧ (p j b).1 = false) ∨
      (σ j = i ∧ (p j b).1 = true ∧ (p i a).1 = false)

/-- **The ring bound for soft conflicts.** Let `n ≥ 3`, let every label have at most `d` neighbours
in other rows, and let `0 ≤ u ≤ 1 / 220` and `s = √(1 - u)`. Then the sum of
`(1 - u) ^ (number of conflicts)` over all choices is at least
`d ^ n * ((1 + s) ^ n + (1 - s) ^ n)`. For `u > 0` equality holds exactly for the rings. -/
theorem ring_bound (G : SimpleGraph (Fin n × Fin (2 * d))) (hn : 3 ≤ n) (hd : 1 ≤ d)
    (degree : ∀ v, {w | w.1 ≠ v.1 ∧ G.Adj v w}.ncard ≤ d) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 220) :
    d ^ n * ((1 + √(1 - u)) ^ n + (1 - √(1 - u)) ^ n) ≤ total G u ∧
      (0 < u → (total G u = d ^ n * ((1 + √(1 - u)) ^ n + (1 - √(1 - u)) ^ n) ↔ IsRing G)) := by
  sorry

/-! ### Conflicts with values in `[0, 1]`

`c i j a b` is the conflict of the label `a` of the row `i` with the label `b` of the row `j`. The
values for `i = j` play no role. -/

/-- The load of the label `a` of the row `i` from the row `j`. -/
noncomputable def load (c : Fin n → Fin n → Fin (2 * d) → Fin (2 * d) → ℝ) (i j : Fin n)
    (a : Fin (2 * d)) : ℝ := (∑ b, c i j a b) / (2 * d)

/-- The mean of `∏ (1 - u * c)` over all choices, with one factor for each pair of rows. -/
noncomputable def mean (c : Fin n → Fin n → Fin (2 * d) → Fin (2 * d) → ℝ) (u : ℝ) : ℝ :=
  (∑ x : Fin n → Fin (2 * d), ∏ p : Fin n × Fin n with p.1 < p.2,
    (1 - u * c p.1 p.2 (x p.1) (x p.2))) / (2 * d) ^ n

/-- The expected number of conflicts. -/
noncomputable def mass (c : Fin n → Fin n → Fin (2 * d) → Fin (2 * d) → ℝ) : ℝ :=
  ∑ p : Fin n × Fin n with p.1 < p.2, (∑ a, ∑ b, c p.1 p.2 a b) / (2 * d) ^ 2

/-- The defect of a pair of rows. It is `0` for a complete link between two halves. -/
noncomputable def defect (c : Fin n → Fin n → Fin (2 * d) → Fin (2 * d) → ℝ) (i j : Fin n) : ℝ :=
  (∑ a, ∑ b, (c i j a b * (2 * (1 / 2 - load c i j a) * (1 / 2 - load c j i b) + 1 / 4 -
    load c i j a * load c j i b) + (1 - c i j a b) * (load c i j a * load c j i b))) / (2 * d) ^ 2

/-- **The ring bound with its gain**, for `0 ≤ u ≤ 1 / 100`. Missing conflicts increase the mean,
and for `u ≤ 1 / 220` so do the defects. The mean for the ring is
`((1 + s) / 2) ^ n + ((1 - s) / 2) ^ n` with `s = √(1 - u)`. -/
theorem log_bound (c : Fin n → Fin n → Fin (2 * d) → Fin (2 * d) → ℝ) (hn : 3 ≤ n) (hd : 1 ≤ d)
    (symm : ∀ i j a b, c i j a b = c j i b a) (nonneg : ∀ i j a b, 0 ≤ c i j a b)
    (le_one : ∀ i j a b, c i j a b ≤ 1) (loads : ∀ i a, ∑ j ∈ univ.erase i, load c i j a ≤ 1 / 2)
    (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 100) :
    Real.log (((1 + √(1 - u)) / 2) ^ n + ((1 - √(1 - u)) / 2) ^ n) + u * (n / 4 - mass c) +
        u ^ 2 / 2 * (1 - 220 * u) * (∑ p : Fin n × Fin n with p.1 < p.2, defect c p.1 p.2) ≤
      Real.log (mean c u) ∧ ∀ i j, i ≠ j → 0 ≤ defect c i j := by
  sorry

end SoftConflictsCheck
