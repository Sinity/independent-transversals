module

public import FourRows
public import FiveRows

/-!
# The verified statements, from Mathlib definitions only

There are `n` rows of labels, `L i` is the set of labels of the row `i`, with weights `w ≥ 0` of sum
`1` in every row. Two labels of different rows are in conflict if they are adjacent in the graph
`G`; edges inside a row play no role.

* `noConflict w G` is the probability that independent labels from the rows have no conflict.
* `unionTerm w G` is the mean value of `1 - m(N(x) ∪ N(y))`, counted only if `x ~ y` and `x' ~ y`.
  Here `x` and `x'` are independent labels of a random row and `y` is a label of a random other row,
  `~` means conflict, `N` is the set of labels in conflict, and `m` is the weight.
* `spread w G` is the mean value of `D(x) ^ 2` for a label `x` of a random row, where `D(x)` is the
  sum of `(m_j(x) - 1 / n) ^ 2` over the other rows `j`, and `m_j(x)` is the weight of the labels of
  the row `j` in conflict with `x`.

`four_rows` and `five_rows` hold for all weights and all graphs. No union condition is assumed, so
`unionTerm w G` can be negative. The numbers `3 / 32` and `24 / 625` are `n! / n ^ n`.
-/

@[expose] public section

open Finset

namespace OneInequalityCheck

open scoped Classical in
/-- The probability that independent labels from the rows have no conflict. -/
noncomputable def noConflict {n : ℕ} {L : Fin n → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (G : SimpleGraph (Σ i, L i)) : ℝ :=
  ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩

open scoped Classical in
/-- The mean value of `1 - m(N(x) ∪ N(y))`, counted only if `x ~ y` and `x' ~ y`. -/
noncomputable def unionTerm {n : ℕ} {L : Fin n → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (G : SimpleGraph (Σ i, L i)) : ℝ :=
  (∑ i, ∑ j with i ≠ j, ∑ x : L i, ∑ x' : L i, ∑ y : L j with
    G.Adj ⟨i, x⟩ ⟨j, y⟩ ∧ G.Adj ⟨i, x'⟩ ⟨j, y⟩, w ⟨i, x⟩ * w ⟨i, x'⟩ * w ⟨j, y⟩ *
      (1 - ∑ z with (z.1 ≠ i ∧ G.Adj ⟨i, x⟩ z) ∨ (z.1 ≠ j ∧ G.Adj ⟨j, y⟩ z), w z)) / (n * (n - 1))

open scoped Classical in
/-- The mean value of `D(x) ^ 2`. -/
noncomputable def spread {n : ℕ} {L : Fin n → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (G : SimpleGraph (Σ i, L i)) : ℝ :=
  (∑ i, ∑ x : L i, w ⟨i, x⟩ *
    (∑ j with i ≠ j, ((∑ y with G.Adj ⟨i, x⟩ ⟨j, y⟩, w ⟨j, y⟩) - 1 / n) ^ 2) ^ 2) / n

/-- **Four rows.** -/
theorem four_rows {L : Fin 4 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) (G : SimpleGraph (Σ i, L i)) :
    3 / 32 + 13 / 2 * unionTerm w G + 64 / 66825 * spread w G ≤ noConflict w G :=
  FourRows.add_terms_le nonneg total

/-- **Five rows.** -/
theorem five_rows {L : Fin 5 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) (G : SimpleGraph (Σ i, L i)) :
    24 / 625 + 154 / 25 * unionTerm w G + 65536 / 256111875 * spread w G ≤ noConflict w G :=
  FiveRows.add_terms_le nonneg total

end OneInequalityCheck

#print axioms OneInequalityCheck.four_rows
#print axioms OneInequalityCheck.five_rows
