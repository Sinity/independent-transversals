module

public import FewRows.Equality
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Discarding zero-weight labels

The equality test for a nonnegative weighting concerns the induced graph on
its positive support. Restriction leaves each total and the probability of
independence unchanged. Only the degree bounds at surviving labels are used.
-/

@[expose] public section

open Finset
open scoped Classical

namespace FewRows

variable {n : ℕ} {L : Fin n → Type*}

/-- The positive-weight part of row `i`. -/
abbrev PositiveLabel (w : (Σ i, L i) → ℝ) (i : Fin n) := {x : L i // 0 < w ⟨i, x⟩}

/-- The row-preserving inclusion of the positive support. -/
def supportIncl (w : (Σ i, L i) → ℝ) (v : Σ i, PositiveLabel w i) : Σ i, L i :=
  ⟨v.1, v.2.val⟩

variable [∀ i, Fintype (L i)] {w : (Σ i, L i) → ℝ}

private lemma sum_support_row (nonneg : ∀ v, 0 ≤ w v) (i : Fin n)
    (g : L i → ℝ) (zero : ∀ x, w ⟨i, x⟩ = 0 → g x = 0) :
    ∑ x : PositiveLabel w i, g x.val = ∑ x, g x := by
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun x hx ↦ ?_) (fun _ ↦ rfl)
  exact zero x (le_antisymm (le_of_not_gt fun h ↦ hx ⟨⟨x, h⟩, rfl⟩) (nonneg _))

lemma total_support (nonneg : ∀ v, 0 ≤ w v) (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (i : Fin n) :
    ∑ x : PositiveLabel w i, w (supportIncl w ⟨i, x⟩) = 1 :=
  (sum_support_row nonneg i (fun x ↦ w ⟨i, x⟩) (fun _ h ↦ h)).trans (total i)

lemma conflicts_support (nonneg : ∀ v, 0 ≤ w v) (H : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2)
    (u : Σ i, PositiveLabel w i) :
    ∑ v with v.1 ≠ u.1 ∧ (H.comap (supportIncl w)).Adj u v, w (supportIncl w v) ≤ 1 / 2 := by
  refine le_of_eq_of_le ?_ (conflicts (supportIncl w u))
  rw [sum_filter, sum_filter, Fintype.sum_sigma, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ ↦ ?_
  exact sum_support_row nonneg i
    (fun x ↦ if i ≠ u.1 ∧ H.Adj (supportIncl w u) ⟨i, x⟩ then w ⟨i, x⟩ else 0)
    (fun x hx ↦ by simp [hx])

/-- Every transversal outside the positive support has product weight zero. -/
lemma sum_independent_support (nonneg : ∀ v, 0 ≤ w v) (H : SimpleGraph (Σ i, L i)) :
    ∑ x : ∀ i, PositiveLabel w i with ∀ i j, i ≠ j →
        ¬ (H.comap (supportIncl w)).Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w (supportIncl w ⟨i, x i⟩) =
      ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ := by
  rw [sum_filter, sum_filter]
  refine Fintype.sum_of_injective (fun x i ↦ (x i).val) (fun x y h ↦ ?_) _ _ (fun x hx ↦ ?_)
    (fun _ ↦ rfl)
  · exact funext fun i ↦ Subtype.ext (congrFun h i)
  · have : ¬ ∀ i, 0 < w ⟨i, x i⟩ := fun h ↦ hx ⟨fun i ↦ ⟨x i, h i⟩, rfl⟩
    obtain ⟨i, hi⟩ := not_forall.mp this
    rw [prod_eq_zero (mem_univ i) (le_antisymm (le_of_not_gt hi) (nonneg _)), ite_self]

variable [NeZero n]

/-- Lift the positive-weight equality criterion to all nonnegative weights.
The two halves and all cross-row edges in the conclusion are on the support. -/
theorem eq_two_div_iff_on_support (nonneg : ∀ v, 0 ≤ w v)
    (total : ∀ i, ∑ x, w ⟨i, x⟩ = 1) (H : SimpleGraph (Σ i, L i))
    (conflicts : ∀ u, ∑ v with v.1 ≠ u.1 ∧ H.Adj u v, w v ≤ 1 / 2)
    (positive : ∀ w' : (Σ i, PositiveLabel w i) → ℝ, (∀ v, 0 < w' v) →
      (∀ i, ∑ x, w' ⟨i, x⟩ = 1) → ∀ H' : SimpleGraph (Σ i, PositiveLabel w i),
      (∀ u, ∑ v with v.1 ≠ u.1 ∧ H'.Adj u v, w' v ≤ 1 / 2) →
      (∑ x : ∀ i, PositiveLabel w i with ∀ i j, i ≠ j → ¬ H'.Adj ⟨i, x i⟩ ⟨j, x j⟩,
        ∏ i, w' ⟨i, x i⟩ = 2 / 2 ^ n ↔
      ∃ A : ∀ i, Set (PositiveLabel w i), (∀ i, ∑ x with x ∈ A i, w' ⟨i, x⟩ = 1 / 2) ∧ IsRing H' A)) :
    ∑ x : ∀ i, L i with ∀ i j, i ≠ j → ¬ H.Adj ⟨i, x i⟩ ⟨j, x j⟩, ∏ i, w ⟨i, x i⟩ = 2 / 2 ^ n ↔
      ∃ A : ∀ i, Set (PositiveLabel w i),
        (∀ i, ∑ x with x ∈ A i, w (supportIncl w ⟨i, x⟩) = 1 / 2) ∧
        IsRing (H.comap (supportIncl w)) A := by
  rw [← sum_independent_support nonneg H]
  exact positive (w ∘ supportIncl w) (fun v ↦ v.2.property) (total_support nonneg total)
    (H.comap (supportIncl w)) (conflicts_support nonneg H conflicts)

end FewRows
