import Split

/-!
# No conflicts between blocks

For small `d` a thin link has no conflicts. Then the product law will do.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
namespace Dat
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] (P : Dat R V L J)

lemma ν0 (v : V) (y : R → L) : 0 ≤ P.ν v y := add_nonneg (mul_nonneg (P.pm0 _ _) (P.f0 _ _ _))
  (mul_nonneg (P.pm0 _ _) (P.f0 _ _ _))

lemma νd (v : V) : Dep (P.Bl v) (P.ν v) := fun y y' h => by
  unfold ν; rw [P.fd true v y y' h, P.fd false v y y' h]

lemma ν1 (v : V) : P.S.E (P.ν v) = 1 := by
  have : P.S.E (P.ν v) = P.pm true v * P.S.E (P.f true v) + P.pm false v * P.S.E (P.f false v) := by
    rw [← P.S.E_smul, ← P.S.E_smul, ← P.S.E_add]; rfl
  rw [this, P.f1, P.f1, mul_one, mul_one, P.pm1]

/-- independence of the blocks -/
lemma E_blocks {G : V → (R → L) → ℝ} (hG : ∀ v, Dep (P.Bl v) (G v)) (s : Finset V) :
    P.S.E (fun y => ∏ v ∈ s, G v y) = ∏ v ∈ s, P.S.E (G v) := by
  induction s using Finset.induction_on with
  | empty => simp [P.S.E_const]
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    rw [P.S.E_indep (A := P.Bl a) (B := s.biUnion P.Bl) ?_ (F := G a)
      (G := fun y => ∏ v ∈ s, G v y) (hG a), ih]
    · exact Dep.prod s fun v hv => (hG v).mono (subset_biUnion_of_mem _ hv)
    · rw [disjoint_left]
      intro r hr h
      obtain ⟨v, hv, h2⟩ := mem_biUnion.1 h
      rw [mem_Bl] at hr h2
      exact ha (hr ▸ h2 ▸ hv)

lemma M_ν (T : Finset R) (v : V) (j : J) (z : R → L) : P.S.M T (fun y => P.ν v y * P.h v j y) z
    = P.pm true v * P.S.M T (fun y => P.f true v y * P.h v j y) z
      + P.pm false v * P.S.M T (fun y => P.f false v y * P.h v j y) z := by
  unfold M
  rw [← P.S.E_smul, ← P.S.E_smul, ← P.S.E_add]
  congr 1; funext y
  unfold ν; ring

/-- the bound of the upper potential from below -/
lemma M_le_hh {W : ℝ → ℝ} (hW : ∀ θ, 0 ≤ θ → θ ≤ 1 → 1 ≤ W θ) (v : V) (j : J) (T : Finset R)
    (z : R → L) : P.S.M T (fun y => P.ν v y * P.h v j y) z ≤ P.hh W v j T z := by
  rw [M_ν]
  have A0 : ∀ b, 0 ≤ P.S.M T (fun y => P.f b v y * P.h v j y) z := fun b =>
    P.S.M_nonneg (fun y => mul_nonneg (P.f0 _ _ _) (P.h0 _ _ _)) _ _
  have ξ0 := P.a.ξ0 (P.Bl v).card
  have w1 : 1 ≤ ∏ r ∈ T, W (P.θ r (z r)) := one_le_prod₀ fun r _ => hW _ (P.θ0 _ _) (P.θ1 _ _)
  have w2 : (1 : ℝ) ≤ 3 ^ T.card := one_le_pow₀ (by norm_num)
  have key : ∀ b (x : ℝ), 1 ≤ x → P.pm b v * P.S.M T (fun y => P.f b v y * P.h v j y) z
      ≤ P.pm b v * (P.S.M T (fun y => P.f b v y * P.h v j y) z + P.a.ξ (P.Bl v).card) * x :=
    fun b x hx => by
      have h1 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ξ0 :
        P.S.M T (fun y => P.f b v y * P.h v j y) z ≤ _) (P.pm0 b v)
      exact h1.trans (le_mul_of_one_le_right (mul_nonneg (P.pm0 b v) (add_nonneg (A0 b) ξ0)) hx)
  exact add_le_add (key true _ w1) (key false _ w2)

/-- **The product law.** -/
theorem small (hX : ∀ r t r' t', ¬ P.X r t r' t') {W : ℝ → ℝ}
    (hW : ∀ θ, 0 ≤ θ → θ ≤ 1 → 1 ≤ W θ) {Γ γ ε' : ℝ} (Γ1 : 1 ≤ Γ) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1)
    (ε0 : 0 ≤ ε') (ε1 : ε' ≤ 1) : ∃ Λ, P.FinalLaw W Γ γ ε' Λ := by
  have key : ∀ (B : Finset V) (G : V → (R → L) → ℝ), (∀ v, Dep (P.Bl v) (G v)) →
      ∑ x, P.S.wt x * (∏ v, P.ν v x) * ∏ v ∈ B, G v x
        = ∏ v ∈ B, P.S.E fun x => P.ν v x * G v x := fun B G hG => by
    have h1 := P.E_blocks (G := fun v x => P.ν v x * if v ∈ B then G v x else 1)
      (fun v => (P.νd v).mul fun y y' h => by
        by_cases hv : v ∈ B
        · simp only [ite_eq_left hv]; exact hG v y y' h
        · simp only [ite_eq_right hv]) univ
    have h2 : ∀ x, ∏ v, (P.ν v x * if v ∈ B then G v x else 1)
        = (∏ v, P.ν v x) * ∏ v ∈ B, G v x := fun x => by
      rw [prod_mul_distrib]; congr 1
      rw [prod_ite_mem, univ_inter]
    simp only [h2] at h1
    refine Eq.trans (sum_congr rfl fun x _ => mul_assoc _ _ _) (h1.trans ?_)
    rw [← prod_subset (subset_univ B) fun v _ hv => ?_]
    · refine prod_congr rfl fun v hv => ?_
      congr 1; funext x; rw [ite_eq_left hv]
    · simp only [ite_eq_right hv, mul_one]; exact P.ν1 v
  have hpin : ∀ v (T : Finset R) (z : R → L) (g : (R → L) → ℝ),
      P.S.E (fun x => P.ν v x * (ind (∀ r ∈ T, x r = z r) * g x))
        = (∏ r ∈ T, P.S.α r (z r)) * P.S.M T (fun x => P.ν v x * g x) z := fun v T z g => by
    rw [← P.S.E_pin']; congr 1; funext x; ring
  refine ⟨fun x => P.S.wt x * ∏ v, P.ν v x, ⟨fun z => mul_nonneg (P.S.wt0 z)
    (prod_nonneg fun v _ => P.ν0 v z), ?_, fun z _ r r' => hX _ _ _ _, fun z hz v => ?_,
    fun B j T z hT => ?_, fun v y => ?_⟩⟩
  · have := key ∅ (fun _ _ => 0) fun v => dep_const _ _
    simpa using this
  · exact fun h => right_ne_zero_of_mul hz (prod_eq_zero (mem_univ v) h)
  · rw [key B (fun v x => ind (∀ r ∈ T v, x r = z r) * P.h v (j v) x) fun v => ?_]
    · refine (prod_le_prod₀ (fun v _ => P.S.E0 fun x => mul_nonneg (P.ν0 v x)
        (mul_nonneg (ind_nonneg _) (P.h0 _ _ _))) fun v _ => ?_).trans
        (le_mul_of_one_le_left (prod_nonneg fun v _ => ?_) (one_le_pow₀ Γ1))
      · rw [hpin]
        have h1 := P.M_le_hh hW v (j v) (T v) z
        have h2 : 0 ≤ ∏ r ∈ T v, P.S.α r (z r) := prod_nonneg fun r _ => P.S.α0 _ _
        have h3 : 1 ≤ Real.exp ε' ^ (T v).card := one_le_pow₀ (Real.one_le_exp ε0)
        have h0 : 0 ≤ P.hh W v (j v) (T v) z := le_trans (P.S.M_nonneg
          (fun y => mul_nonneg (P.ν0 _ _) (P.h0 _ _ _)) _ _) h1
        have h4 := mul_le_mul_of_nonneg_left h1 h2
        have h5 := mul_le_mul_of_nonneg_right h3 (mul_nonneg h0 h2)
        linarith
      · have h0 : 0 ≤ P.hh W v (j v) (T v) z := le_trans (P.S.M_nonneg
          (fun y => mul_nonneg (P.ν0 _ _) (P.h0 _ _ _)) _ _) (P.M_le_hh hW v (j v) (T v) z)
        exact mul_nonneg h0 (mul_nonneg (by positivity) (prod_nonneg fun r _ => P.S.α0 _ _))
    · refine Dep.mul (fun y y' h => ind_congr (forall_congr' fun r => forall_congr' fun hr => ?_))
        (P.hd v (j v))
      rw [h r (hT v hr)]
  · have h1 := key {v} (fun v x => ind (∀ r ∈ P.Bl v, x r = y r)) fun v z z' h =>
      ind_congr (forall_congr' fun r => forall_congr' fun hr => by rw [h r hr])
    simp only [prod_singleton] at h1
    rw [h1]
    have h2 := hpin v (P.Bl v) y fun _ => 1
    simp only [mul_one] at h2
    have h3 : P.S.M (P.Bl v) (P.ν v) y = P.ν v y := by
      unfold M
      rw [← P.S.E_const (P.ν v y)]
      congr 1; funext z
      exact P.νd v _ _ fun r hr => piecewise_eq_of_mem _ _ _ hr
    have h4 : (fun x => P.ν v x) = P.ν v := rfl
    rw [h4] at h2
    rw [h2, h3, mul_comm (∏ r ∈ P.Bl v, _)]
    refine mul_le_of_le_one_left (mul_nonneg (P.ν0 _ _) (prod_nonneg fun r _ => P.S.α0 _ _)) ?_
    exact mul_le_one₀ γ1 (by linarith) (by linarith)

end Dat
end
end Thick
