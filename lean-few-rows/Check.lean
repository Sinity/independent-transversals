module

public import FewRows

/-!
# What is proved, from Mathlib definitions only

There are `n` rows of labels `L 0, ..., L (n - 1)` and a graph `G` on all labels. An independent
transversal is a choice `x` of one label from each row with no edge between two chosen labels. Edges
inside a row play no role.

* `four_rows`, ..., `seven_rows`: if every row has `2 * d` labels and every label has at most `d`
  neighbours in the other rows, then there are at least `2 * d ^ n` independent transversals.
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

open scoped Classical in
theorem seven_weighted_rows {L : Fin 7 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    2 / 2 ^ 7 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  FewRows.rows7_two_div_le nonneg total G conflicts

theorem seven_rows {L : Fin 7 → Type*} (d : ℕ) (size : ∀ r, Nat.card (L r) = 2 * d)
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ 7 ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  FewRows.two_mul_pow_le_of_two_div_le d size G degree fun w nonneg total conflicts ↦
    seven_weighted_rows w nonneg total G conflicts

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
  FewRows.eq_two_mul_pow_iff_of_proves FewRows.rows4_proves FewRows.rows4_hasEqualityTerms
    (by decide) (by decide) hd size G degree

theorem five_rows_eq_iff {L : Fin 5 → Type*} {d : ℕ} (hd : 0 < d)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = 2 * d ^ 5 ↔
      ∃ A : ∀ r, Set (L r), (∀ r, (A r).ncard = d) ∧ IsRing G A :=
  FewRows.eq_two_mul_pow_iff_of_proves FewRows.rows5_proves FewRows.rows5_hasEqualityTerms
    (by decide) (by decide) hd size G degree

theorem six_rows_eq_iff {L : Fin 6 → Type*} {d : ℕ} (hd : 0 < d)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = 2 * d ^ 6 ↔
      ∃ A : ∀ r, Set (L r), (∀ r, (A r).ncard = d) ∧ IsRing G A :=
  FewRows.eq_two_mul_pow_iff_of_proves FewRows.rows6_proves FewRows.rows6_hasEqualityTerms
    (by decide) (by decide) hd size G degree

open scoped Classical in
theorem four_weighted_rows_eq_iff {L : Fin 4 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (pos : ∀ v, 0 < w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 4 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing G A :=
  FewRows.eq_two_div_iff_of_proves FewRows.rows4_proves FewRows.rows4_hasEqualityTerms
    (by decide) (by decide) w pos total G conflicts

open scoped Classical in
theorem five_weighted_rows_eq_iff {L : Fin 5 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (pos : ∀ v, 0 < w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 5 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing G A :=
  FewRows.eq_two_div_iff_of_proves FewRows.rows5_proves FewRows.rows5_hasEqualityTerms
    (by decide) (by decide) w pos total G conflicts

open scoped Classical in
theorem six_weighted_rows_eq_iff {L : Fin 6 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (pos : ∀ v, 0 < w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 6 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing G A :=
  FewRows.eq_two_div_iff_of_proves FewRows.rows6_proves FewRows.rows6_hasEqualityTerms
    (by decide) (by decide) w pos total G conflicts

open scoped Classical in
theorem seven_weighted_rows_eq_iff {L : Fin 7 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (pos : ∀ v, 0 < w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 7 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ IsRing G A :=
  FewRows.eq_two_div_iff_of_keyMean ⟨by decide, by decide, by decide⟩ (by decide) (by decide)
    (fun v ↦ (pos v).le) total G conflicts
    (FewRows.rows7_hasRing _ (FewRows.loop_ofSimpleGraph _ _ _ _) pos)

theorem seven_rows_eq_iff {L : Fin 7 → Type*} {d : ℕ} (hd : 0 < d)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = 2 * d ^ 7 ↔
      ∃ A : ∀ r, Set (L r), (∀ r, (A r).ncard = d) ∧ IsRing G A :=
  FewRows.eq_two_mul_pow_iff_of_eq_two_div_iff hd size G degree fun w pos total conflicts ↦
    seven_weighted_rows_eq_iff w pos total G conflicts

#print axioms four_rows
#print axioms five_rows
#print axioms six_rows
#print axioms seven_rows
#print axioms four_weighted_rows
#print axioms five_weighted_rows
#print axioms six_weighted_rows
#print axioms seven_weighted_rows
#print axioms four_rows_eq_iff
#print axioms five_rows_eq_iff
#print axioms six_rows_eq_iff
#print axioms seven_rows_eq_iff
#print axioms four_weighted_rows_eq_iff
#print axioms five_weighted_rows_eq_iff
#print axioms six_weighted_rows_eq_iff
#print axioms seven_weighted_rows_eq_iff
