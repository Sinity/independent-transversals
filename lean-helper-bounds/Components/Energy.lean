import Components.Law
import Components.Minimax

/-!
# A law with few agreements on every closed family

There are `n` rows of `2 * d` labels, and every label has at most `d` neighbours. `F` is a nonempty
family of independent transversals in which a label without neighbours among the other chosen labels
may always be written into its row. For every `t ≥ 0`:

* `target`: every nonnegative weight `Q` on words has a member `X` of `F` with
  `∑ τ, Q τ * (1 + d * t) ^ #{i | X i = τ i} ≤ (4.71 * (1 + t)) ^ n * ∑ τ, Q τ`;
* `law`: some probability law `P` on `F` has
  `∑ σ, P σ * (1 + d * t) ^ #{i | σ i = τ i} ≤ (4.71 * (1 + t)) ^ n` for every word `τ`;
* `energy`: the same law has two independent samples with
  `∑ σ, ∑ τ, P σ * P τ * (1 + d * t) ^ #{i | σ i = τ i} ≤ (4.71 * (1 + t)) ^ n`.

All statements are in the terms of Mathlib.
-/

namespace Components

open Finset Function

variable {n d : ℕ}

theorem agr_eq (s : ℝ) (X τ : Fin n → Fin (2 * d)) :
    Potential.agr s univ X τ = (1 + s) ^ #{i | X i = τ i} := by
  rw [Potential.agr, prod_ite, prod_const, prod_const_one, mul_one]

open scoped Classical in
theorem target (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d))) (hF : F.Nonempty)
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → update f i a ∈ F)
    (Q : (Fin n → Fin (2 * d)) → ℝ) (hQ : ∀ τ, 0 ≤ Q τ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ X ∈ F, ∑ τ, Q τ * (1 + d * t) ^ #{i | X i = τ i} ≤ (4.71 * (1 + t)) ^ n * ∑ τ, Q τ := by
  have h := least_potential (Potential.closed_cross hd G hdeg F hind hmove) hF hQ ht
  simpa only [Potential.pot, agr_eq, Fintype.card_fin] using h

open scoped Classical in
theorem law (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d))) (hF : F.Nonempty)
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → update f i a ∈ F)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ P : (Fin n → Fin (2 * d)) → ℝ, (∀ σ, 0 ≤ P σ) ∧ (∀ σ, σ ∉ F → P σ = 0) ∧ ∑ σ, P σ = 1 ∧
      ∀ τ : Fin n → Fin (2 * d), ∑ σ, P σ * (1 + d * t) ^ #{i | σ i = τ i} ≤
        (4.71 * (1 + t)) ^ n := by
  have : Nonempty F := hF.to_subtype
  obtain ⟨p, hp0, hp1, hp⟩ := exists_law
    (fun (x : F) (τ : Fin n → Fin (2 * d)) ↦ (1 + d * t : ℝ) ^ #{i | x.1 i = τ i})
    ((4.71 * (1 + t)) ^ n) fun Q hQ ↦ by
      obtain ⟨X, hX, h⟩ := target hd G hdeg F hF hind hmove Q hQ ht
      exact ⟨⟨X, hX⟩, h⟩
  let P : (Fin n → Fin (2 * d)) → ℝ := fun σ ↦ if h : σ ∈ F then p ⟨σ, h⟩ else 0
  have hP (x : F) : P x.1 = p x := by simp [P, x.2]
  have h0 (σ) (h : σ ∉ F) : P σ = 0 := by simp [P, h]
  have hsum (f : (Fin n → Fin (2 * d)) → ℝ) (hf : ∀ σ, σ ∉ F → f σ = 0) :
      ∑ σ, f σ = ∑ x : F, f x.1 := by
    rw [sum_coe_sort F f]
    exact (sum_subset (subset_univ F) fun σ _ h ↦ hf σ h).symm
  refine ⟨P, fun σ ↦ ?_, h0, ?_, fun τ ↦ ?_⟩
  · by_cases h : σ ∈ F
    · rw [hP ⟨σ, h⟩]
      exact hp0 _
    · rw [h0 σ h]
  · rw [hsum P h0, sum_congr rfl fun x _ ↦ hP x, hp1]
  · rw [hsum _ fun σ h ↦ by simp [h0 σ h], sum_congr rfl fun x _ ↦ by rw [hP x]]
    exact hp τ

open scoped Classical in
theorem energy (hd : 1 ≤ d) (G : SimpleGraph (Fin n × Fin (2 * d)))
    (hdeg : ∀ v, #{w | G.Adj v w} ≤ d) (F : Finset (Fin n → Fin (2 * d))) (hF : F.Nonempty)
    (hind : ∀ f ∈ F, ∀ i j, i ≠ j → ¬ G.Adj (i, f i) (j, f j))
    (hmove : ∀ f ∈ F, ∀ i a, (∀ j, j ≠ i → ¬ G.Adj (i, a) (j, f j)) → update f i a ∈ F)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ P : (Fin n → Fin (2 * d)) → ℝ, (∀ σ, 0 ≤ P σ) ∧ (∀ σ, σ ∉ F → P σ = 0) ∧ ∑ σ, P σ = 1 ∧
      ∑ σ, ∑ τ, P σ * P τ * (1 + d * t) ^ #{i | σ i = τ i} ≤ (4.71 * (1 + t)) ^ n := by
  obtain ⟨P, h0, h1, h2, h⟩ := law hd G hdeg F hF hind hmove ht
  refine ⟨P, h0, h1, h2, ?_⟩
  rw [sum_comm]
  calc _ = ∑ τ, P τ * ∑ σ, P σ * (1 + d * t) ^ #{i | σ i = τ i} := by
        refine sum_congr rfl fun τ _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun σ _ ↦ by ring
    _ ≤ ∑ τ, P τ * (4.71 * (1 + t)) ^ n :=
        sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left (h τ) (h0 τ)
    _ = _ := by rw [← sum_mul, h2, one_mul]

end Components

#print axioms Components.target
#print axioms Components.law
#print axioms Components.energy
