module

public import FewRows.Eight.PatternEquality
public import FewRows.Eight.Data.Compact.Instance

/-!
# Eight rows

`FewRows.Compact.layers` holds the arithmetic for all three steps of the certificate
`certificates/rows8.gz`, checked by the kernel in the generated files of
`FewRows/Eight/Data/Compact`. The theorems follow the conventions of `Check.lean`: edges inside
a row play no role, `IsRing` is the same condition as there, and `eight_weighted_rows` allows
labels of weight 0. In `eight_weighted_rows_support_eq_iff` the ring and its halves refer to the
labels of positive weight. `EightBKO.lean` states the results with Mathlib definitions only.

Developed by OpenAI Codex and Anthropic Claude under Sinity's direction.
-/

public section

open Finset

namespace FewRows.Compact

theorem tests : layers.EqualityTests where
  row := ⟨row, rowMem, rowTest⟩
  star := cover1
  closedStar := cover2
  doubleEdge := cover3
  rectangle := cover4
  triangle := cover5
  square := cover6

end FewRows.Compact

open FewRows.Compact

open scoped Classical in
/-- Independent draws from eight finite probability rows. -/
theorem eight_weighted_rows {L : Fin 8 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    2 / 2 ^ 8 ≤ ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ :=
  layers.weighted nonneg total G conflicts

open scoped Classical in
/-- The equality criterion, including rows containing labels of weight zero. -/
theorem eight_weighted_rows_support_eq_iff {L : Fin 8 → Type*} [∀ i, Fintype (L i)]
    (w : (Σ i, L i) → ℝ) (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1)
    (G : SimpleGraph (Σ i, L i)) (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 8 ↔
      ∃ A : ∀ i, Set (FewRows.PositiveLabel w i),
        (∀ i, ∑ x with x ∈ A i, w (FewRows.supportIncl w ⟨i, x⟩) = 1 / 2) ∧
        FewRows.IsRing (G.comap (FewRows.supportIncl w)) A :=
  tests.support_eq_iff w nonneg total G conflicts

open scoped Classical in
/-- With positive weights the entire graph between rows is prescribed at equality. -/
theorem eight_weighted_rows_eq_iff {L : Fin 8 → Type*} [∀ i, Fintype (L i)] (w : (Σ i, L i) → ℝ)
    (pos : ∀ v, 0 < w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (G : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ G.Adj u v, w v ≤ 1 / 2) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ 8 ↔
      ∃ A : ∀ i, Set (L i), (∀ i, ∑ x with x ∈ A i, w ⟨i, x⟩ = 1 / 2) ∧ FewRows.IsRing G A :=
  tests.weighted_eq_iff w pos total G conflicts

/-- The degree bound includes the trivial case of empty rows. -/
theorem eight_rows {L : Fin 8 → Type*} (d : ℕ) (size : ∀ r, Nat.card (L r) = 2 * d)
    (G : SimpleGraph (Σ r, L r)) (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    2 * d ^ 8 ≤ {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard :=
  layers.count d size G degree

/-- Equality in the count for positive degree parameter. -/
theorem eight_rows_eq_iff {L : Fin 8 → Type*} {d : ℕ} (hd : 0 < d)
    (size : ∀ r, Nat.card (L r) = 2 * d) (G : SimpleGraph (Σ r, L r))
    (degree : ∀ v, {u | u.1 ≠ v.1 ∧ G.Adj v u}.ncard ≤ d) :
    {x : ∀ r, L r | ∀ r s, r ≠ s → ¬ G.Adj ⟨r, x r⟩ ⟨s, x s⟩}.ncard = 2 * d ^ 8 ↔
      ∃ A : ∀ r, Set (L r), (∀ r, (A r).ncard = d) ∧ FewRows.IsRing G A :=
  tests.count_eq_iff hd size G degree

#print axioms layers
#print axioms tests
#print axioms eight_weighted_rows
#print axioms eight_weighted_rows_support_eq_iff
#print axioms eight_weighted_rows_eq_iff
#print axioms eight_rows
#print axioms eight_rows_eq_iff
