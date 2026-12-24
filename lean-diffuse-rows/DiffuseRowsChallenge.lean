module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card

/-!
The statements of `DiffuseRows/Main.lean` without proofs, for Comparator.
-/

@[expose] public section

/-!
# Rows whose conflicts are spread over other rows

`R` is the finite set of rows, `L r` the set of labels of row `r`, and `G` a graph on all labels.
Edges inside a row play no role. Every row has `2 * d` labels and every label has at most `d`
neighbours in the other rows. `link G j i` is the largest number of neighbours that a label of row
`j` has in row `i`.
-/

namespace DiffuseRows

open Finset Real

open scoped Classical

/-- The largest number of neighbours of a label of row `j` in row `i`. -/
noncomputable def link {R : Type*} {L : R → Type*} (G : SimpleGraph (Σ r, L r))
    (j i : R) : ℕ :=
  ⨆ v : L j, {w : L i | G.Adj ⟨j, v⟩ ⟨i, w⟩}.ncard

section Count

variable {R : Type*} [Fintype R] {L : R → Type*} [∀ r, Fintype (L r)]

/-- Every row has `2 * d` labels, and every label has at most `d` neighbours in the other rows. If
for every row `i` the links from the other rows to row `i` have sum at most `c * d`, `c < 2`, then
there are at least `(d * exp (g c)) ^ n` independent transversals, where
`g c = (log 2 + log (2 - c)) / 3 + log (3 - c) / 6`. -/
theorem pow_mul_exp_le_of_sum_link_le (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) {c : ℝ} (hc : c < 2)
    (sums : ∀ i, ∑ j with j ≠ i, (link G j i : ℝ) ≤ c * d) :
    (d : ℝ) ^ Fintype.card R *
        exp (Fintype.card R * ((log 2 + log (2 - c)) / 3 + log (3 - c) / 6))
      ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- The same with a bound `δ * d`, `δ ≤ 1`, for every single link. -/
theorem pow_mul_exp_le_of_link_le (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, Fintype.card (L r) = 2 * d) {c δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : c < 2)
    (links : ∀ j i, j ≠ i → (link G j i : ℝ) ≤ δ * d)
    (sums : ∀ i, ∑ j with j ≠ i, (link G j i : ℝ) ≤ c * d) :
    (d : ℝ) ^ Fintype.card R *
        exp (Fintype.card R * (log (4 - 2 * c) / 3 + log (4 - 2 * c + c * (c - δ) / 2) / 6))
      ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

end Count

section Two

variable {R : Type} [Fintype R] [Nonempty R] {L : R → Type} [∀ r, Fintype (L r)]

/-- **Diffuse rows.** Every row has `2 * d` labels, and every label has at most `d` neighbours in
the other rows. If for every row `i` the links from the other rows to row `i` have sum at most
`1.47 * d`, then there are at least `2 * d ^ n` independent transversals. -/
theorem two_mul_pow_le_of_sum_link_le (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (sums : ∀ i, ∑ j with j ≠ i, (link G j i : ℝ) ≤ 1.47 * d) :
    2 * d ^ Fintype.card R
      ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

/-- **Diffuse rows with links of at most `d / 2`.** If every link between two rows is at most
`d / 2`, the sum of the links to a row may be `1.5 * d`. -/
theorem two_mul_pow_le_of_link_le_half (G : SimpleGraph (Σ r, L r)) (d : ℕ)
    (size : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d)
    (links : ∀ j i, j ≠ i → 2 * link G j i ≤ d)
    (sums : ∀ i, ∑ j with j ≠ i, (link G j i : ℝ) ≤ 1.5 * d) :
    2 * d ^ Fintype.card R
      ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard := by
  sorry

end Two

end DiffuseRows
