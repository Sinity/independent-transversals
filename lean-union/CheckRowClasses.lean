module

public import FiveRows
public import FourRows
public import RowClasses
public import ThreeRows
import Mathlib.Tactic.NormNum

/-!
# The case of equality in the form of classes, from Mathlib definitions only

There are `n` rows of labels, `L 0`, ..., `L (n - 1)`, for `n = 3, 4, 5`, and a graph `G` on all
labels. Two labels of different rows are in conflict if they are adjacent; edges inside a row play
no role. The assumption `union` says: for every conflict `u v`, at most `r` labels are in conflict
with `u` or with `v` (in the theorems with weights `w`: labels of total mass at most `1`).

* `three_rows_classes`, `four_rows_classes`, `five_rows_classes`: every row has `r` labels. There
  are exactly `2 r ^ 3 / 9`, `3 r ^ 4 / 32`, `24 r ^ 5 / 625` choices of one label from each row
  without conflict if and only if the labels fall into `n` classes, each with `r / n` labels in
  every row, and two labels of different rows are in conflict exactly if they are in the same class.
  The function `c` gives the class of a label. The case `r = 0` is included.
* `three_weighted_rows_classes`, `four_weighted_rows_classes`, `five_weighted_rows_classes`: the
  same for a random choice with the probabilities `w`. Every class has mass `1 / n` in every row,
  and the condition on conflicts is for labels of positive weight.
-/

public section

open Finset

theorem three_rows_classes {L : Fin 3 → Type*} [∀ i, Finite (L i)] (r : ℕ)
    (size : ∀ i, Nat.card (L i) = r) (G : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {x | (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x)}.ncard ≤ r) :
    9 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = 2 * r ^ 3 ↔
    ∃ c : (Σ i, L i) → Fin 3, (∀ i k, 3 * {a | c ⟨i, a⟩ = k}.ncard = r) ∧
      ∀ u v, u.1 ≠ v.1 → (G.Adj u v ↔ c u = c v) :=
  RowClasses.equality_iff (by norm_num) size fun pos ↦ ThreeRows.count_eq_iff pos size G union

open scoped Classical in
theorem three_weighted_rows_classes {L : Fin 3 → Type*} [∀ i, Fintype (L i)]
    (w : (Σ i, L i) → ℝ) (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    (G : SimpleGraph (Σ i, L i)) (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 9 ↔
    ∃ c : (Σ i, L i) → Fin 3, (∀ i k, ∑ a with c ⟨i, a⟩ = k, w ⟨i, a⟩ = 1 / 3) ∧
      ∀ u v, u.1 ≠ v.1 → 0 < w u → 0 < w v → (G.Adj u v ↔ c u = c v) :=
  (ThreeRows.eq_two_ninths_iff nonneg total union).trans
    (RowClasses.weighted_iff (by norm_num) nonneg one_pos (by norm_num) total)

theorem four_rows_classes {L : Fin 4 → Type*} [∀ i, Finite (L i)] (r : ℕ)
    (size : ∀ i, Nat.card (L i) = r) (G : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {x | (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x)}.ncard ≤ r) :
    32 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = 3 * r ^ 4 ↔
    ∃ c : (Σ i, L i) → Fin 4, (∀ i k, 4 * {a | c ⟨i, a⟩ = k}.ncard = r) ∧
      ∀ u v, u.1 ≠ v.1 → (G.Adj u v ↔ c u = c v) :=
  RowClasses.equality_iff (by norm_num) size fun pos ↦ FourRows.count_eq_iff pos size G union

open scoped Classical in
theorem four_weighted_rows_classes {L : Fin 4 → Type*} [∀ i, Fintype (L i)]
    (w : (Σ i, L i) → ℝ) (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    (G : SimpleGraph (Σ i, L i)) (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 3 / 32 ↔
    ∃ c : (Σ i, L i) → Fin 4, (∀ i k, ∑ a with c ⟨i, a⟩ = k, w ⟨i, a⟩ = 1 / 4) ∧
      ∀ u v, u.1 ≠ v.1 → 0 < w u → 0 < w v → (G.Adj u v ↔ c u = c v) :=
  (FourRows.eq_three_div_iff nonneg total union).trans
    (RowClasses.weighted_iff (by norm_num) nonneg one_pos (by norm_num) total)

theorem five_rows_classes {L : Fin 5 → Type*} [∀ i, Finite (L i)] (r : ℕ)
    (size : ∀ i, Nat.card (L i) = r) (G : SimpleGraph (Σ i, L i))
    (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      {x | (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x)}.ncard ≤ r) :
    625 * {x : ∀ i, L i | ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩}.ncard = 24 * r ^ 5 ↔
    ∃ c : (Σ i, L i) → Fin 5, (∀ i k, 5 * {a | c ⟨i, a⟩ = k}.ncard = r) ∧
      ∀ u v, u.1 ≠ v.1 → (G.Adj u v ↔ c u = c v) :=
  RowClasses.equality_iff (by norm_num) size fun pos ↦ FiveRows.count_eq_iff pos size G union

open scoped Classical in
theorem five_weighted_rows_classes {L : Fin 5 → Type*} [∀ i, Fintype (L i)]
    (w : (Σ i, L i) → ℝ) (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ l, w ⟨i, l⟩ = 1)
    (G : SimpleGraph (Σ i, L i)) (union : ∀ u v, u.1 ≠ v.1 → G.Adj u v →
      ∑ x with (x.1 ≠ u.1 ∧ G.Adj u x) ∨ (x.1 ≠ v.1 ∧ G.Adj v x), w x ≤ 1) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ G.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 24 / 625 ↔
    ∃ c : (Σ i, L i) → Fin 5, (∀ i k, ∑ a with c ⟨i, a⟩ = k, w ⟨i, a⟩ = 1 / 5) ∧
      ∀ u v, u.1 ≠ v.1 → 0 < w u → 0 < w v → (G.Adj u v ↔ c u = c v) :=
  (FiveRows.eq_twentyFour_div_iff nonneg total union).trans
    (RowClasses.weighted_iff (by norm_num) nonneg one_pos (by norm_num) total)

#print axioms RowClasses.count_iff
#print axioms RowClasses.weighted_iff
#print axioms three_rows_classes
#print axioms three_weighted_rows_classes
#print axioms four_rows_classes
#print axioms four_weighted_rows_classes
#print axioms five_rows_classes
#print axioms five_weighted_rows_classes
