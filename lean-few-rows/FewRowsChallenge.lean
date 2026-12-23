module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card

/-!
# Four to seven rows: statements

The 16 theorems of `Check.lean`, stated with `sorry` and with Mathlib definitions only. The proofs
are in `Check.lean`; `comparator.json` names the two files for Comparator.

There are `n` rows of labels `L 0, ..., L (n - 1)` and a graph `G` on all labels. An independent
transversal is a choice `x` of one label from each row with no edge between two chosen labels. Edges
inside a row play no role.

* `four_rows`, ..., `seven_rows`: if every row has `2 * d` labels and every label has at most `d`
  neighbours in the other rows, then there are at least `2 * d ^ n` independent transversals. For
  `d = 0` this is only the trivial inequality `0 ≤ N`, and a row may then also be infinite, because
  `Nat.card` is `0` for infinite types. For `0 < d` all rows are finite.
* `four_weighted_rows`, ..., `seven_weighted_rows`: if every row carries a probability `w` and the
  neighbours of every label in the other rows have total weight at most `1 / 2`, then labels chosen
  independently from the rows form an independent transversal with probability at least `2 / 2 ^ n`.
* `four_rows_eq_iff`, ..., `seven_rows_eq_iff` and `four_weighted_rows_eq_iff`, ...,
  `seven_weighted_rows_eq_iff`: for `0 < d` and for positive weights the bound is attained exactly
  by the rings, defined in `IsRing`, whose halves have `d` labels or weight `1 / 2`.
-/

public section

@[expose] public section

open Finset

theorem four_rows {L : Fin 4 → Type*} (d : ℕ) (size : ∀ r, Nat.card (L r) = 2 * d)
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ 4 ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  sorry

theorem five_rows {L : Fin 5 → Type*} (d : ℕ) (size : ∀ r, Nat.card (L r) = 2 * d)
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ 5 ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  sorry

theorem six_rows {L : Fin 6 → Type*} (d : ℕ) (size : ∀ r, Nat.card (L r) = 2 * d)
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ 6 ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  sorry

open scoped Classical in
theorem four_weighted_rows {L : Fin 4 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    2 / 2 ^ 4 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  sorry

open scoped Classical in
theorem five_weighted_rows {L : Fin 5 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    2 / 2 ^ 5 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  sorry

open scoped Classical in
theorem six_weighted_rows {L : Fin 6 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    2 / 2 ^ 6 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  sorry

open scoped Classical in
theorem seven_weighted_rows {L : Fin 7 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    2 / 2 ^ 7 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  sorry

theorem seven_rows {L : Fin 7 → Type*} (d : ℕ) (size : ∀ r, Nat.card (L r) = 2 * d)
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ 7 ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  sorry

/-- The edges between different rows form a ring: `pos` numbers the rows around a circle, and the
labels in `A i` are joined to the labels outside `A j` in the next row `j`, and to no others. -/
def IsRing {n : ℕ} [NeZero n] {L : Fin n → Type*} (G : SimpleGraph (Σ r, L r))
    (A : ∀ r, Set (L r)) : Prop :=
  ∃ pos : Equiv.Perm (Fin n), ∀ i j x y, i ≠ j → (G.Adj ⟨i, x⟩ ⟨j, y⟩ ↔
    (pos j = pos i + 1 ∧ x ∈ A i ∧ y ∉ A j) ∨ (pos i = pos j + 1 ∧ y ∈ A j ∧ x ∉ A i))

theorem four_rows_eq_iff {L : Fin 4 → Type*} {d : ℕ} (hd : 0 < d)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = 2 * d ^ 4 ↔
      ∃ A : ∀ r, Set (L r), (∀ r, (A r).ncard = d) ∧ IsRing G A :=
  sorry

theorem five_rows_eq_iff {L : Fin 5 → Type*} {d : ℕ} (hd : 0 < d)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = 2 * d ^ 5 ↔
      ∃ A : ∀ r, Set (L r), (∀ r, (A r).ncard = d) ∧ IsRing G A :=
  sorry

theorem six_rows_eq_iff {L : Fin 6 → Type*} {d : ℕ} (hd : 0 < d)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = 2 * d ^ 6 ↔
      ∃ A : ∀ r, Set (L r), (∀ r, (A r).ncard = d) ∧ IsRing G A :=
  sorry

open scoped Classical in
theorem four_weighted_rows_eq_iff {L : Fin 4 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (pos : ∀ v, 0 < w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 4 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing G A :=
  sorry

open scoped Classical in
theorem five_weighted_rows_eq_iff {L : Fin 5 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (pos : ∀ v, 0 < w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 5 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing G A :=
  sorry

open scoped Classical in
theorem six_weighted_rows_eq_iff {L : Fin 6 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (pos : ∀ v, 0 < w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 6 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing G A :=
  sorry

open scoped Classical in
theorem seven_weighted_rows_eq_iff {L : Fin 7 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (pos : ∀ v, 0 < w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 7 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing G A :=
  sorry

theorem seven_rows_eq_iff {L : Fin 7 → Type*} {d : ℕ} (hd : 0 < d)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = 2 * d ^ 7 ↔
      ∃ A : ∀ r, Set (L r), (∀ r, (A r).ncard = d) ∧ IsRing G A :=
  sorry
