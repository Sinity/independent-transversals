module

public import FiveRows

/-!
# What is proved, from Mathlib definitions only

There are five rows of labels, `L 0`, ..., `L 4`, and a graph `G` on all labels. Two labels of
different rows are in conflict if they are adjacent; edges inside a row play no role. The assumption
`union` says: for every conflict `u v`, the labels in conflict with `u` or with `v` have total mass
at most `1` (in the third and fourth theorem: there are at most `r` of them).

* `five_weighted_rows`: if one label is chosen from each row, independently and with the
  probabilities `w`, then with probability at least `24 / 625 = 5! / 5 ^ 5` there is no conflict.
* `five_weighted_rows_equality`: the probability is exactly `24 / 625` if and only if every label of
  positive weight is in conflict with mass `1 / 5` in each other row, and conflict is transitive
  between labels of positive weight in different rows. So there are five classes of mass `1 / 5`.
* `five_rows`: if every row has `r` labels, then at least `24 r ^ 5 / 625` of the `r ^ 5` choices
  have no conflict.
* `five_rows_equality`: there are exactly `24 r ^ 5 / 625` such choices if and only if every label
  is in conflict with exactly `r / 5` labels of each other row, and conflict is transitive between
  different rows.
-/

public section

open Finset

open scoped Classical in
theorem five_weighted_rows {L : Fin 5 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1) :
    24 / 625 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  FiveRows.twentyFour_div_le nonneg total union

open scoped Classical in
theorem five_weighted_rows_equality {L : Fin 5 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 24 / 625 ↔
    (∀ i j, i ≠ j → ∀ a, 0 < w ⟨i, a⟩ → ∑ b with G.Adj ⟨i, a⟩ ⟨j, b⟩, w ⟨j, b⟩ = 1 / 5) ∧
    ∀ x : ∀ i, L i, (∀ i, 0 < w ⟨i, x i⟩) → ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      G.Adj ⟨i, x i⟩ ⟨j, x j⟩ → G.Adj ⟨i, x i⟩ ⟨k, x k⟩ → G.Adj ⟨j, x j⟩ ⟨k, x k⟩ :=
  FiveRows.eq_twentyFour_div_iff nonneg total union

theorem five_rows {L : Fin 5 → Type*} [∀ i, Finite (L i)] (r : ℕ)
    (size : ∀ i, Nat.card (L i) = r) (G : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {x | (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x)}.ncard ≤ r) :
    24 * r ^ 5 ≤ 625 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard :=
  FiveRows.twentyFour_mul_pow_le_count r size G union

theorem five_rows_equality {L : Fin 5 → Type*} [∀ i, Finite (L i)] (r : ℕ) (pos : 0 < r)
    (size : ∀ i, Nat.card (L i) = r) (G : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {x | (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x)}.ncard ≤ r) :
    625 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = 24 * r ^ 5 ↔
    (∀ i j, i ≠ j → ∀ a, 5 * {b | G.Adj ⟨i, a⟩ ⟨j, b⟩}.ncard = r) ∧
    ∀ x : ∀ i, L i, ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      G.Adj ⟨i, x i⟩ ⟨j, x j⟩ → G.Adj ⟨i, x i⟩ ⟨k, x k⟩ → G.Adj ⟨j, x j⟩ ⟨k, x k⟩ :=
  FiveRows.count_eq_iff pos size G union

#print axioms five_weighted_rows
#print axioms five_weighted_rows_equality
#print axioms five_rows
#print axioms five_rows_equality
