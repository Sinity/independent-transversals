module

public import FewRows

/-!
# What is proved, from Mathlib definitions only

There are `n` rows of labels `L 0, ..., L (n - 1)` and a graph `G` on all labels. An independent
transversal is a choice `x` of one label from each row with no edge between two chosen labels. Edges
inside a row play no role.

* `four_rows`, `five_rows`, `six_rows`: if every row has `2 * d` labels and every label has at most
  `d` neighbours in the other rows, then there are at least `2 * d ^ n` independent transversals.
* `four_weighted_rows`, `five_weighted_rows`, `six_weighted_rows`: if every row carries a
  probability `w` and the neighbours of every label in the other rows have total weight at most
  `1 / 2`, then labels chosen independently from the rows form an independent transversal with
  probability at least `2 / 2 ^ n`.
-/

public section

@[expose] public section

open Finset

theorem four_rows {L : Fin 4 → Type*} (d : ℕ) (size : ∀ r, Nat.card (L r) = 2 * d)
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ 4 ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  FewRows.two_mul_pow_le_of_proves FewRows.rows4_proves d size G degree

theorem five_rows {L : Fin 5 → Type*} (d : ℕ) (size : ∀ r, Nat.card (L r) = 2 * d)
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ 5 ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  FewRows.two_mul_pow_le_of_proves FewRows.rows5_proves d size G degree

theorem six_rows {L : Fin 6 → Type*} (d : ℕ) (size : ∀ r, Nat.card (L r) = 2 * d)
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ 6 ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  FewRows.two_mul_pow_le_of_proves FewRows.rows6_proves d size G degree

open scoped Classical in
theorem four_weighted_rows {L : Fin 4 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    2 / 2 ^ 4 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  FewRows.two_div_le_of_proves FewRows.rows4_proves w nonneg total G conflicts

open scoped Classical in
theorem five_weighted_rows {L : Fin 5 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    2 / 2 ^ 5 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  FewRows.two_div_le_of_proves FewRows.rows5_proves w nonneg total G conflicts

open scoped Classical in
theorem six_weighted_rows {L : Fin 6 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    2 / 2 ^ 6 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  FewRows.two_div_le_of_proves FewRows.rows6_proves w nonneg total G conflicts

#print axioms four_rows
#print axioms five_rows
#print axioms six_rows
#print axioms four_weighted_rows
#print axioms five_weighted_rows
#print axioms six_weighted_rows
