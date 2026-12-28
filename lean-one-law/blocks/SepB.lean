import Sep

/-!
# Exact marginals: separation
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
attribute [-instance] instDecidableEqProd

/-- the laws with the bounds for sets that meet two blocks -/
def Bas.Laws {k : ℕ} {K δ : ℝ} {R V L : Type*} [Fintype R] [Fintype L]
    (I : Bas k K δ R V L) : Set ((R → L) → ℝ) :=
  {Λ | (∀ z, 0 ≤ Λ z) ∧ ∑ z, Λ z = 1 ∧ (∀ z, Λ z ≠ 0 → ∀ r r', ¬ I.X r (z r) r' (z r')) ∧
    ∀ A : Finset R, (∃ r ∈ A, ∃ r' ∈ A, I.β r ≠ I.β r') →
      I.d ^ A.card * ∑ y, marginal Λ A y ^ 2 ≤ 1 / 2}

lemma marginal_sq {R L : Type*} [Fintype R] [Fintype L] (Λ : (R → L) → ℝ) (A : Finset R) :
    ∑ y, marginal Λ A y ^ 2 = ∑ x, Λ x * ∑ x', Λ x' * ind (∀ r ∈ A, x' r = x r) := by
  have h := sum_marginal Λ A (marginal Λ A)
  simp only [pow_two]
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  unfold marginal
  refine sum_congr rfl fun x' _ => ?_
  have e : ((fun i : A => x' i) = fun i : A => x i) ↔ ∀ r ∈ A, x' r = x r :=
    ⟨fun h r hr => congrFun h ⟨r, hr⟩, fun h => funext fun r => h r r.2⟩
  by_cases h1 : ∀ r ∈ A, x' r = x r
  · rw [ind_true h1, ite_eq_left (e.2 h1), mul_one]
  · rw [ind_false h1, ite_eq_right fun h2 => h1 (e.1 h2), mul_zero]

variable {R V L : Type*} [Fintype R] [Fintype V] [Fintype L] {k : ℕ} {K δ : ℝ}

lemma marginal_comb (Λ Λ' : (R → L) → ℝ) (a b : ℝ) (A : Finset R) (y : A → L) :
    marginal (a • Λ + b • Λ') A y = a * marginal Λ A y + b * marginal Λ' A y := by
  unfold marginal
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  split_ifs
  · simp
  · simp

lemma Laws_convex (I : Bas k K δ R V L) : Convex ℝ I.Laws := by
  intro Λ h Λ' h' a b ha hb hab
  refine ⟨fun z => ?_, ?_, fun z hz => ?_, fun A hA => ?_⟩
  · have := h.1 z; have := h'.1 z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, h.2.1, h'.2.1, mul_one, mul_one, hab]
  · by_cases h1 : Λ z = 0
    · by_cases h2 : Λ' z = 0
      · refine absurd ?_ hz; simp [h1, h2]
      · exact h'.2.2.1 z h2
    · exact h.2.2.1 z h1
  · have e1 := h.2.2.2 A hA
    have e2 := h'.2.2.2 A hA
    have e3 : ∑ y, marginal (a • Λ + b • Λ') A y ^ 2
        ≤ a * ∑ y, marginal Λ A y ^ 2 + b * ∑ y, marginal Λ' A y ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      rw [marginal_comb]
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (marginal Λ A y - marginal Λ' A y))]
    have d0 : 0 ≤ I.d ^ A.card := pow_nonneg I.d0.le _
    have e4 := mul_le_mul_of_nonneg_left e3 d0
    have e5 := mul_le_mul_of_nonneg_left e1 ha
    have e6 := mul_le_mul_of_nonneg_left e2 hb
    linarith

lemma Laws_compact (I : Bas k K δ R V L) : IsCompact I.Laws := by
  have hsub : I.Laws ⊆ Set.Icc (0 : (R → L) → ℝ) 1 := fun Λ h =>
    ⟨fun z => h.1 z, fun z => by
      have := single_le_sum (f := Λ) (fun z _ => h.1 z) (mem_univ z)
      rw [h.2.1] at this; exact this⟩
  have e : I.Laws = (⋂ z, {Λ | 0 ≤ Λ z}) ∩ ({Λ | ∑ z, Λ z = 1} ∩
      ((⋂ z, {Λ | (∃ r r', I.X r (z r) r' (z r')) → Λ z = 0}) ∩
        ⋂ A : Finset R, {Λ | (∃ r ∈ A, ∃ r' ∈ A, I.β r ≠ I.β r') →
          I.d ^ A.card * ∑ y, marginal Λ A y ^ 2 ≤ 1 / 2})) := by
    ext Λ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun z => ?_) Iff.rfl))
    constructor
    · rintro h ⟨r, r', h1⟩
      by_contra h2
      exact h h2 r r' h1
    · intro h h1 r r' h2
      exact h1 (h ⟨r, r', h2⟩)
  have cm : ∀ (A : Finset R) (y : A → L), Continuous fun Λ : (R → L) → ℝ => marginal Λ A y :=
    fun A y => by
      unfold marginal
      refine continuous_finsetSum _ fun z _ => ?_
      split_ifs
      · exact continuous_apply z
      · exact continuous_const
  refine isCompact_Icc.of_isClosed_subset ?_ hsub
  rw [e]
  refine IsClosed.inter (isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z))
    (IsClosed.inter (isClosed_eq (continuous_finsetSum _ fun z _ => continuous_apply z)
      continuous_const) (IsClosed.inter (isClosed_iInter fun z => ?_) (isClosed_iInter fun A => ?_)))
  · by_cases h : ∃ r r', I.X r (z r) r' (z r')
    · have : {Λ : (R → L) → ℝ | (∃ r r', I.X r (z r) r' (z r')) → Λ z = 0} = {Λ | Λ z = 0} := by
        ext Λ; exact ⟨fun h1 => h1 h, fun h1 _ => h1⟩
      rw [this]; exact isClosed_eq (continuous_apply z) continuous_const
    · have : {Λ : (R → L) → ℝ | (∃ r r', I.X r (z r) r' (z r')) → Λ z = 0} = Set.univ := by
        ext Λ; exact ⟨fun _ => trivial, fun _ h1 => absurd h1 h⟩
      rw [this]; exact isClosed_univ
  · by_cases h : ∃ r ∈ A, ∃ r' ∈ A, I.β r ≠ I.β r'
    · have : {Λ : (R → L) → ℝ | (∃ r ∈ A, ∃ r' ∈ A, I.β r ≠ I.β r') →
          I.d ^ A.card * ∑ y, marginal Λ A y ^ 2 ≤ 1 / 2}
          = {Λ | I.d ^ A.card * ∑ y, marginal Λ A y ^ 2 ≤ 1 / 2} := by
        ext Λ; exact ⟨fun h1 => h1 h, fun h1 _ => h1⟩
      rw [this]
      exact isClosed_le (continuous_const.mul (continuous_finsetSum _ fun y _ => (cm A y).pow 2))
        continuous_const
    · have : {Λ : (R → L) → ℝ | (∃ r ∈ A, ∃ r' ∈ A, I.β r ≠ I.β r') →
          I.d ^ A.card * ∑ y, marginal Λ A y ^ 2 ≤ 1 / 2} = Set.univ := by
        ext Λ; exact ⟨fun _ => trivial, fun _ h1 => absurd h1 h⟩
      rw [this]; exact isClosed_univ

/-- the marginals on the blocks -/
def Bas.mg (I : Bas k K δ R V L) : ((R → L) → ℝ) →ₗ[ℝ] (V × (R → L) → ℝ) where
  toFun Λ p := ∑ x, Λ x * ind (∀ r ∈ univ.filter (fun r => I.β r = p.1), x r = p.2 r)
  map_add' Λ Λ' := by
    funext p; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c Λ := by
    funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

/-- **No functional separates.** -/
lemma no_sep (k1 : 1 ≤ k) (K1 : 1 ≤ K) {s ω₂ C : ℝ} (hs : s = 1 / (1000000 * k))
    (hC : C = 4 * 3 ^ k * (1 + 1 / (s / 2))) (hω : ω₂ = s ^ 2 / (4 * C))
    (hδ : ∀ I : Inp k (2 * (K + 1)) (s / 2) δ R V L, ∃ Λ, I.MLaw (ω₂ ^ 2) C Λ)
    (I : Bas k K δ R V L) (g : V → (R → L) → ℝ)
    (gd : ∀ v, Dep (univ.filter fun r => I.β r = v) (g v))
    (fg : ∀ v, I.S.E (fun y => I.f v y * g v y) = 0) :
    ∃ Λ ∈ I.Laws, ∀ v, 0 ≤ ∑ x, Λ x * g v x := by
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have s0 : 0 < s := by rw [hs]; positivity
  have s2 : s ≤ 1 / 1000 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have C1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ 1 / (s / 2) := by positivity
    rw [hC]; exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have αp : ∀ r t, 0 < I.S.α r t := fun r t => by
    rw [I.hα]; have := I.d0; positivity
  let 𝒟 : Finset (V → Finset (R → L)) := univ.filter fun D =>
    ∀ v, I.S.Adm (univ.filter fun r => I.β r = v) (I.f v) (g v) s (D v)
  obtain ⟨D, hD, hmax⟩ := 𝒟.exists_max_image (fun D => ∑ v, (D v).card)
    ⟨fun _ => ∅, mem_filter.2 ⟨mem_univ _, fun v => Adm.empty _ s0⟩⟩
  have hDv := (mem_filter.1 hD).2
  obtain ⟨Λ, H⟩ := hδ (I.inp k1 K1 hs g D gd hDv)
  refine ⟨Λ, ⟨H.nn, H.one, H.ok, fun A hA => by rw [marginal_sq]; exact H.en A hA⟩, fun v => ?_⟩
  by_contra hneg
  push Not at hneg
  have p0 : ∀ y : R → L, 0 < ∏ r ∈ univ.filter (fun r => I.β r = v), I.S.α r (y r) := fun y =>
    prod_pos fun r _ => αp _ _
  obtain ⟨D', h1, h2⟩ := (hDv v).step I.S (ρ := I.S.dens Λ (univ.filter fun r => I.β r = v))
    (ω₂ := ω₂) (C := C) (I.f0 v) (I.f1 v) (I.fd v) (gd v) s0 s2 (fg v) (I.S.dens_dep _ _) (by
      have h3 := I.S.dens_E αp Λ (dep_const (univ.filter fun r => I.β r = v) (1 : ℝ))
      simp only [mul_one] at h3
      exact h3.trans H.one) C1 hω (fun y => by
      unfold Sys.dens
      rw [le_div_iff₀ (p0 y), mul_assoc]; exact H.lo v y) (fun y => by
      unfold Sys.dens
      rw [div_le_iff₀ (p0 y), mul_assoc]; exact H.up v y) (by
      rw [I.S.dens_E αp Λ (gd v)]; exact hneg)
  have h3 : update D v D' ∈ 𝒟 := by
    refine mem_filter.2 ⟨mem_univ _, fun w => ?_⟩
    by_cases hw : w = v
    · subst hw; rw [update_self]; exact h2
    · rw [update_of_ne hw]; exact hDv w
  have h4 := hmax _ h3
  have h5 : ∑ w, (D w).card < ∑ w, (update D v D' w).card := by
    refine sum_lt_sum (fun w _ => ?_) ⟨v, mem_univ _, ?_⟩
    · by_cases hw : w = v
      · subst hw; rw [update_self]; exact card_le_card h1.1
      · rw [update_of_ne hw]
    · rw [update_self]; exact card_lt_card h1
  beta_reduce at h4
  omega

/-- **Theorem 7.1 of the paper for densities.** -/
theorem exact_law {k : ℕ} (k1 : 1 ≤ k) {K : ℝ} (K1 : 1 ≤ K) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (R V L : Type) [Fintype R] [Fintype V] [Fintype L] (I : Bas k K δ R V L),
      ∃ Λ ∈ I.Laws, ∀ v y, ∑ x, Λ x * ind (∀ r ∈ univ.filter (fun r => I.β r = v), x r = y r)
        = I.f v y * ∏ r ∈ univ.filter (fun r => I.β r = v), I.S.α r (y r) := by
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 / (1000000 * k) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have s2 : s ≤ 1 / 1000 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 4 * 3 ^ k * (1 + 1 / (s / 2)) := ⟨_, rfl⟩
  obtain ⟨ω₂, hω⟩ : ∃ ω₂ : ℝ, ω₂ = s ^ 2 / (4 * C) := ⟨_, rfl⟩
  have C1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    have h2 : 0 ≤ 1 / (s / 2) := by positivity
    rw [hC]; exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have ω0 : 0 < ω₂ := by rw [hω]; positivity
  have ω1 : ω₂ ≤ 1 := by
    rw [hω, div_le_one (by positivity)]; nlinarith
  obtain ⟨δ, δ0, hδ⟩ := mode_law k1 (M₁ := 2 * (K + 1)) (η₀ := s / 2) (ω := ω₂ ^ 2) (by linarith)
    (by linarith) (by linarith) (by positivity) (pow_le_one₀ ω0.le ω1)
  rw [← hC] at hδ
  refine ⟨δ, δ0, fun R V L _ _ _ I => ?_⟩
  by_contra hcon
  let t : V × (R → L) → ℝ := fun p =>
    I.f p.1 p.2 * ∏ r ∈ univ.filter (fun r => I.β r = p.1), I.S.α r (p.2 r)
  have ht : t ∉ I.mg '' I.Laws := by
    rintro ⟨Λ, h1, h2⟩
    exact hcon ⟨Λ, h1, fun v y => congrFun h2 (v, y)⟩
  have cont : Continuous I.mg := LinearMap.continuous_of_finiteDimensional _
  obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_closed_point ((Laws_convex I).linear_image I.mg)
    ((Laws_compact I).image cont).isClosed ht
  obtain ⟨c, hc⟩ : ∃ c : V × (R → L) → ℝ, ∀ q, φ q = ∑ p, q p * c p := by
    refine ⟨fun p => φ (Pi.single p 1), fun q => ?_⟩
    have := LinearMap.pi_apply_eq_sum_univ φ.toLinearMap q
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    rw [this]
    refine sum_congr rfl fun p _ => ?_
    congr 2
    funext i
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  let g₀ : V → (R → L) → ℝ := fun v x =>
    ∑ y, ind (∀ r ∈ univ.filter (fun r => I.β r = v), x r = y r) * c (v, y)
  have g₀d : ∀ v, Dep (univ.filter fun r => I.β r = v) (g₀ v) := fun v x x' h => by
    refine sum_congr rfl fun y _ => ?_
    rw [ind_congr (forall_congr' fun r => forall_congr' fun hr => by rw [h r hr])]
  have e1 : ∀ Λ, φ (I.mg Λ) = ∑ v, ∑ x, Λ x * g₀ v x := fun Λ => by
    rw [hc, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    simp only [g₀, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    change (∑ x, Λ x * ind _) * c (v, y) = _
    rw [sum_mul]
    exact sum_congr rfl fun x _ => mul_assoc _ _ _
  have e2 : φ t = ∑ v, I.S.E (fun x => I.f v x * g₀ v x) := by
    rw [hc, Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    have h3 : ∀ y, t (v, y) = ∑ x, I.S.wt x * I.f v x
        * ind (∀ r ∈ univ.filter (fun r => I.β r = v), x r = y r) := fun y => by
      have h4 := I.S.E_pin' (univ.filter fun r => I.β r = v) y (I.f v)
      rw [I.S.M_dep (I.fd v)] at h4
      change I.f v y * _ = _
      rw [mul_comm, ← h4]
      exact sum_congr rfl fun x _ => by ring
    simp only [h3, g₀, E, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by ring
  obtain ⟨Λ, hΛ, h3⟩ := no_sep k1 K1 hs hC hω (hδ R V L) I
    (fun v x => g₀ v x - I.S.E (fun x => I.f v x * g₀ v x))
    (fun v x x' h => by beta_reduce; rw [g₀d v x x' h]) (fun v => by
      have e3 : (fun y => I.f v y * (g₀ v y - I.S.E (fun x => I.f v x * g₀ v x)))
          = fun y => I.f v y * g₀ v y - I.S.E (fun x => I.f v x * g₀ v x) * I.f v y := by
        funext y; ring
      rw [e3, I.S.E_sub, I.S.E_smul, show I.S.E (fun y => I.f v y) = 1 from I.f1 v]; ring)
  have h4 := h1 _ ⟨Λ, hΛ, rfl⟩
  rw [e1] at h4
  rw [e2] at h2
  have h5 : ∀ v, I.S.E (fun x => I.f v x * g₀ v x) ≤ ∑ x, Λ x * g₀ v x := fun v => by
    have h6 := h3 v
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h6
    rw [hΛ.2.1, one_mul] at h6
    linarith
  have h7 := sum_le_sum fun v (_ : v ∈ univ) => h5 v
  linarith

end
end Thick
