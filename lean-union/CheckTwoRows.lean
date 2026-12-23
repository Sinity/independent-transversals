module

public import TwoRows

/-!
# What is proved, from Mathlib definitions only

There are two rows of labels, `L 0` and `L 1`, and a graph `G` on all labels. Two labels of
different rows are in conflict if they are adjacent; edges inside a row play no role. The assumption
`union` says: for every conflict `u v`, the labels in conflict with `u` or with `v` have total mass
at most `1` (for counts: there are at most `r` of them).

* `two_weighted_rows`: if one label is chosen from each row, independently and with the
  probabilities `w`, then with probability at least `1 / 2 = 2! / 2 ^ 2` there is no conflict.
* `two_weighted_rows_equality`: the probability is exactly `1 / 2` if and only if every label of
  positive weight is in conflict with mass `1 / 2` in the other row.
* `two_rows_count`: if every row has `r` labels, then at least `r ^ 2 / 2` of the `r ^ 2` choices
  have no conflict.
* `two_rows_count_equality`: there are exactly `r ^ 2 / 2` such choices if and only if every label
  is in conflict with exactly `r / 2` labels of the other row.
-/

public section

open Finset

open scoped Classical in
theorem two_weighted_rows {L : Fin 2 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1) :
    1 / 2 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  TwoRows.half_le nonneg total union

open scoped Classical in
theorem two_weighted_rows_equality {L : Fin 2 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 1 / 2 ↔
    ∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with G.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = 1 / 2 :=
  TwoRows.eq_half_iff nonneg total union

theorem two_rows_count {L : Fin 2 → Type*} [∀ i, Finite (L i)] (r : ℕ)
    (size : ∀ i, Nat.card (L i) = r) (G : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {x | (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x)}.ncard ≤ r) :
    r ^ 2 ≤ 2 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard := by
  rcases r.eq_zero_or_pos with rfl | pos
  · simp
  · exact (TwoRows.sq_le_count pos size union).1

theorem two_rows_count_equality {L : Fin 2 → Type*} [∀ i, Finite (L i)] (r : ℕ) (pos : 0 < r)
    (size : ∀ i, Nat.card (L i) = r) (G : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {x | (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x)}.ncard ≤ r) :
    2 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = r ^ 2 ↔
    ∀ i j, i ≠ j → ∀ a, 2 * {b | G.Adj ⟨i, a⟩ ⟨j, b⟩}.ncard = r :=
  (TwoRows.sq_le_count pos size union).2

#print axioms two_weighted_rows
#print axioms two_weighted_rows_equality
#print axioms two_rows_count
#print axioms two_rows_count_equality
