import Worst.Sharp

/-!
# Positive masses and the empty-weight normalization

Restrict each row to its positive support. Weights of choices outside
the image vanish, so erasing zero labels preserves every row probability.
The same proof applies to the counterexamples, which may have zero labels.
-/

open Neutral Finset
open scoped Classical
namespace Worst
noncomputable section

namespace Support
variable {R : Type} {L : R → Type} (m : (Σ r, L r) → ℝ)

abbrev Label (i : R) := {a : L i // 0 < m ⟨i,a⟩}
def incl (u : Σ i, Label m i) : Σ i, L i := ⟨u.1, u.2.val⟩
def extend (x : ∀ i, Option (Label m i)) (i : R) := (x i).map Subtype.val

lemma extend_inj : Function.Injective (extend m) := by
  intro x y he
  funext i
  exact Option.map_injective Subtype.val_injective (congrFun he i)

lemma extend_mem {x : ∀ i, Option (L i)} (h : ∀ i a, x i = some a → 0 < m ⟨i,a⟩) :
    x ∈ Set.range (extend m) := by
  have hh (i : R) : ∃ b : Option (Label m i), b.map Subtype.val = x i := by
    cases he : x i with
    | none => exact ⟨none, rfl⟩
    | some a => exact ⟨some ⟨a, h i a he⟩, rfl⟩
  choose b hb using hh
  exact ⟨b, funext hb⟩

variable (G : SimpleGraph (Σ r, L r))

lemma choice_iff (A : Finset R) (x : ∀ i, Option (Label m i)) :
    IsChoice (G.comap (incl m)) A x ↔ IsChoice G A (extend m x) := by
  constructor
  · intro h
    refine ⟨fun i hi ↦ by simp [extend, h.1 i hi], ?_⟩
    intro i j hij a b ha hb
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hb
    exact h.2 i j hij u v hu hv
  · intro h
    refine ⟨fun i hi ↦ Option.map_eq_none_iff.mp (h.1 i hi), ?_⟩
    intro i j hij a b ha hb
    exact h.2 i j hij a.val b.val (by simp [extend, ha]) (by simp [extend, hb])

variable [Fintype R] [∀ i, Fintype (L i)]

theorem system (hG : IsSystem G m) : IsSystem (G.comap (incl m)) (m ∘ incl m) := by
  have sum (i : R) (f : L i → ℝ) (hf : ∀ a, m ⟨i,a⟩ = 0 → f a = 0) :
      ∑ a : Label m i, f a.val = ∑ a, f a := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ ↦ rfl)
    intro a ha
    exact hf a (le_antisymm (not_lt.mp fun hp ↦ ha ⟨⟨a,hp⟩,rfl⟩) (hG.nonneg _))
  refine ⟨fun v ↦ v.2.property.le, fun i ↦ ?_, fun v ↦ ?_⟩
  · exact (sum i (fun a ↦ m ⟨i,a⟩) (fun _ h ↦ h)).trans (hG.rows i)
  apply le_trans _ (hG.conflicts (incl m v))
  rw [sum_filter, sum_filter, Fintype.sum_sigma, Fintype.sum_sigma]
  apply le_of_eq
  refine sum_congr rfl fun i _ ↦ ?_
  exact sum i (fun a ↦ if i ≠ v.1 ∧ G.Adj (incl m v) ⟨i,a⟩ then m ⟨i,a⟩ else 0)
    (fun a ha ↦ by simp [ha])

theorem count_eq (hG : IsSystem G m) (z : R → ℝ) (A : Finset R) :
    count (G.comap (incl m)) (m ∘ incl m) z A = count G m z A := by
  rw [count, count, sum_filter, sum_filter]
  refine Fintype.sum_of_injective (extend m) (extend_inj m) _ _ ?_ ?_
  · intro x hx
    by_cases h : IsChoice G A x
    · rw [ite_eq_left h]
      have hbad := mt (extend_mem m (x := x)) hx
      push Not at hbad
      obtain ⟨i, a, hi, hle⟩ := hbad
      have hiA : i ∈ A := by
        by_contra hn
        rw [h.1 i hn] at hi
        contradiction
      rw [weight]
      refine prod_eq_zero hiA ?_
      simpa only [hi, Option.elim_some] using le_antisymm hle (hG.nonneg _)
    · exact ite_eq_right h
  · intro x
    simp only [choice_iff]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    cases hi : x i <;> simp [extend, hi, incl]

theorem occupancy_eq_support (hG : IsSystem G m) {t : ℝ} (ht : 0 < t) (i : R) :
    occupancy (G.comap (incl m)) (m ∘ incl m) t i = occupancy G m t i := by
  rw [occupancy_eq (system m G hG).nonneg ht, occupancy_eq hG.nonneg ht]
  simp only [← CheckFree.count_eq_count, count_eq m G hG]

end Support

section
variable {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
  (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ)

/-- The hard-conflict probability with label weights `m` and empty weight `z`. -/
def useAt (z : ℝ) (i : R) : ℝ :=
  (∑ x with IsChoice G univ x ∧ x i ≠ none, weight m (fun _ ↦ z) univ x) /
    count G m (fun _ ↦ z) univ

theorem useAt_eq {t : ℝ} (ht : 0 < t) (i : R) : useAt G m (1/t) i = occupancy G m t i := by
  have hw (x : ∀ i, Option (L i)) :
      weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x =
        t ^ Fintype.card R * weight m (fun _ ↦ 1/t) univ x := by
    rw [weight, weight, ← card_univ, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    cases x j <;> simp [ht.ne']
  simp only [useAt, occupancy, Z, count, hw, ← mul_sum]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ ht.ne')]

end

/-- The probability set with strictly positive label masses, using the
manuscript's vacancy weights at hard conflicts. -/
def positiveValues (t : ℝ) : Set ℝ :=
  {p | ∃ (R : Type) (L : R → Type) (_ : Fintype R) (_ : ∀ r, Fintype (L r))
    (G : SimpleGraph (Σ r, L r)) (m : (Σ r, L r) → ℝ) (i : R),
    IsSystem G m ∧ (∀ v, 0 < m v) ∧ useAt G m (1/t) i = p}

theorem positiveValues_eq {t : ℝ} (ht : 0 < t) : positiveValues t = rowValues t := by
  ext p
  constructor
  · rintro ⟨R, L, _, _, G, m, i, hG, -, rfl⟩
    exact ⟨R, L, _, _, G, m, i, hG, (useAt_eq G m ht i).symm⟩
  · rintro ⟨R, L, _, _, G, m, i, hG, rfl⟩
    exact ⟨R, Support.Label m, _, _, _, _, i, Support.system m G hG, fun v ↦ v.2.property,
      (useAt_eq _ _ ht i).trans (Support.occupancy_eq_support m G hG ht i)⟩

end
end Worst
