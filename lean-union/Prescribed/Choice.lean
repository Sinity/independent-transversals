module

public import Conflicts
public import Prescribed.SmallRows

/-!
# Random choices of one label from every row

If the prescribed probabilities have sum `1` in every row, then a random partial transversal with
these probabilities has a label in every row. So it is a random choice of one label from every
row.
-/

@[expose] public section

namespace Prescribed
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → Type*} [∀ i, Fintype (L i)]
  [∀ i, DecidableEq (L i)] {G : SimpleGraph (Σ i, L i)}

omit [∀ i, DecidableEq (L i)] in
/-- The sum over a row. -/
theorem sum_row (p : (Σ i, L i) → ℝ) (i : ι) : ∑ v with v.1 = i, p v = ∑ a, p ⟨i, a⟩ := by
  rw [sum_filter, Fintype.sum_sigma,
    sum_eq_single i (fun j _ hj => sum_eq_zero fun a _ => ite_eq_right hj)
      fun h => absurd (mem_univ i) h]
  simp

omit [∀ i, DecidableEq (L i)] in
/-- The size of a row. -/
theorem size_fst (v : Σ i, L i) : size Sigma.fst v = Fintype.card (L v.1) := by
  have h := sum_row (L := L) (fun _ => 1) v.1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- The set of the labels chosen by `f`. -/
def graphOf (f : ∀ i, L i) : Finset (Σ i, L i) := univ.image fun i => ⟨i, f i⟩

omit [∀ i, Fintype (L i)] in
theorem mem_graphOf {f : ∀ i, L i} {i : ι} {a : L i} : ⟨i, a⟩ ∈ graphOf f ↔ f i = a := by
  simp only [graphOf, mem_image, mem_univ, true_and]
  refine ⟨?_, fun h => ⟨i, by rw [h]⟩⟩
  rintro ⟨j, h⟩
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  exact eq_of_heq h

/-- From a random partial transversal to a random choice. -/
theorem exists_choice {p : (Σ i, L i) → ℝ} (total : ∀ i, ∑ a, p ⟨i, a⟩ = 1)
    (h : ∃ μ, IsLaw (partials G.conflicts Sigma.fst) μ ∧ ∀ v, marginal μ v = p v) :
    ∃ ν : (∀ i, L i) → ℝ, (∀ f, 0 ≤ ν f) ∧ ∑ f, ν f = 1 ∧
      (∀ f, ν f ≠ 0 → ∀ i j, i ≠ j → ¬G.Adj ⟨i, f i⟩ ⟨j, f j⟩) ∧
      ∀ i a, ∑ f with f i = a, ν f = p ⟨i, a⟩ := by
  obtain ⟨μ, law, hμ⟩ := h
  have occurs : ∀ S, μ S ≠ 0 → IsPartial G.conflicts Sigma.fst S := fun S hS =>
    mem_partials.1 (by_contra fun h => hS (law.supp S h))
  -- a set that occurs has at most one label in every row, and exactly one on average
  have full : ∀ S, μ S ≠ 0 → ∀ i, ∃ a, (⟨i, a⟩ : Σ i, L i) ∈ S := by
    intro S hS i
    by_contra! none
    let c : (Σ i, L i) → ℝ := fun v => if v.1 = i then 1 else 0
    have le : ∀ T, μ T * ∑ v ∈ T, c v ≤ μ T := by
      intro T
      by_cases h : μ T = 0
      · rw [h, zero_mul]
      · refine mul_le_of_le_one_right (law.nonneg T) ?_
        have one : #{v ∈ T | v.1 = i} ≤ 1 := card_le_one.2 fun x hx y hy => by
          obtain ⟨hx, hxi⟩ := mem_filter.1 hx
          obtain ⟨hy, hyi⟩ := mem_filter.1 hy
          exact (occurs T h).inj x hx y hy (hxi.trans hyi.symm)
        rw [sum_boole]
        exact_mod_cast one
    have lt : ∑ T, μ T * ∑ v ∈ T, c v < ∑ T, μ T := by
      refine sum_lt_sum (fun T _ => le T) ⟨S, mem_univ S, ?_⟩
      rw [sum_eq_zero, mul_zero]
      · exact (law.nonneg S).lt_of_ne' hS
      · rintro ⟨j, a⟩ hv
        refine ite_eq_right ?_
        rintro rfl
        exact none a hv
    rw [← sum_mul_marginal, law.total] at lt
    refine lt.ne ?_
    simp only [hμ, c, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, sum_row, total]
  have inj : Function.Injective (graphOf (L := L)) := fun f g h => by
    funext i
    exact (mem_graphOf.1 (h ▸ mem_graphOf.2 rfl)).symm
  have onto : ∀ S, μ S ≠ 0 → ∃ f, graphOf f = S := by
    intro S hS
    choose f hf using full S hS
    refine ⟨f, ?_⟩
    ext ⟨i, a⟩
    rw [mem_graphOf]
    refine ⟨fun h => h ▸ hf i, fun h => ?_⟩
    exact eq_of_heq (Sigma.mk.inj_iff.1 ((occurs S hS).inj _ (hf i) _ h rfl)).2
  have sum_eq : ∀ q : Finset (Σ i, L i) → Prop, [DecidablePred q] →
      ∑ f with q (graphOf f), μ (graphOf f) = ∑ S with q S, μ S := by
    intro q _
    refine sum_of_injOn graphOf inj.injOn (fun f hf => by simpa using hf) (fun S hS hS' => ?_)
      fun _ _ => rfl
    by_contra h
    obtain ⟨f, rfl⟩ := onto S h
    exact hS' ⟨f, by simpa using hS, rfl⟩
  refine ⟨fun f => μ (graphOf f), fun f => law.nonneg _, ?_, fun f hf i j hij hadj => ?_,
    fun i a => ?_⟩
  · have := sum_eq fun _ => True
    simp only [filter_true] at this
    exact this.trans law.total
  · exact (occurs _ hf).indep ⟨i, f i⟩ (mem_graphOf.2 rfl) ⟨j, f j⟩ (mem_graphOf.2 rfl)
      ⟨hij.symm, hadj⟩
  · rw [← hμ, marginal, ← sum_eq fun S => (⟨i, a⟩ : Σ i, L i) ∈ S]
    exact sum_congr (filter_congr fun f _ => mem_graphOf.symm) fun _ _ => rfl

end Prescribed
