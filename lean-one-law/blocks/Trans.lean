import SepB

/-!
# Words of a block and words on all rows

`gen_law` is Theorem 7.1 of the paper for laws on the words of the blocks, for arbitrary finite types.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
attribute [-instance] instDecidableEqProd

/-- a mean over words that only looks at some rows -/
lemma Sys.E_restrict {R L I : Type*} [Fintype R] [Fintype L] [Fintype I] [DecidableEq I] [Nonempty L]
    (S : Sys R L)
    {c : ℝ} (hα : ∀ r t, S.α r t = c) {e : I → R} (he : Injective e) (h : (I → L) → ℝ) :
    S.E (fun y => h fun i => y (e i)) = c ^ Fintype.card I * ∑ z, h z := by
  have h1 : ∀ z : I → L, S.E (fun y => ind ((fun i => y (e i)) = z)) = c ^ Fintype.card I :=
    fun z => by
      have h2 := S.E_pin' (univ.image e) (extend e z fun _ => Classical.arbitrary L) fun _ => 1
      rw [M_const, mul_one, prod_congr rfl fun r _ => hα r _, prod_const,
        card_image_of_injective _ he, card_univ] at h2
      rw [← h2]
      congr 1; funext y
      rw [mul_one]
      refine ind_congr ⟨fun h3 r hr => ?_, fun h3 => funext fun i => ?_⟩
      · obtain ⟨i, _, rfl⟩ := mem_image.1 hr
        rw [he.extend_apply]; exact congrFun h3 i
      · have := h3 (e i) (mem_image_of_mem _ (mem_univ i))
        rwa [he.extend_apply] at this
  calc S.E (fun y => h fun i => y (e i))
      = S.E (fun y => ∑ z, h z * ind ((fun i => y (e i)) = z)) := by
        congr 1; funext y
        rw [sum_eq_single fun i => y (e i)]
        · rw [ind_true rfl, mul_one]
        · intro z _ hz; rw [ind_false fun h3 => hz h3.symm, mul_zero]
        · exact fun h3 => absurd (mem_univ _) h3
    _ = ∑ z, h z * S.E (fun y => ind ((fun i => y (e i)) = z)) := by
        rw [S.E_fsum]; exact sum_congr rfl fun z _ => S.E_smul _ _
    _ = _ := by
        rw [mul_sum]; exact sum_congr rfl fun z _ => by rw [h1, mul_comm]

/-- marginals as means of indicators -/
lemma marg_ind₀ {I L : Type*} [Fintype I] [Fintype L] (P : (I → L) → ℝ) (T : Finset I) (z : I → L) :
    marginal P T (fun i => z i) = ∑ x, P x * ind (∀ i ∈ T, x i = z i) := by
  unfold marginal
  refine sum_congr rfl fun x _ => ?_
  have e : ((fun i : T => x i) = fun i : T => z i) ↔ ∀ r ∈ T, x r = z r :=
    ⟨fun h r hr => congrFun h ⟨r, hr⟩, fun h => funext fun r => h r r.2⟩
  by_cases h1 : ∀ r ∈ T, x r = z r
  · rw [ind_true h1, ite_eq_left (e.2 h1), mul_one]
  · rw [ind_false h1, ite_eq_right fun h2 => h1 (e.1 h2), mul_zero]

/-- the same for any choice of the decidable equality -/
lemma marg_ind {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] (P : (I → L) → ℝ)
    (T : Finset I) (z : I → L) :
    marginal P T (fun i => z i) = ∑ x, P x * ind (∀ i ∈ T, x i = z i) := by
  convert marg_ind₀ P T z

lemma marginal_sq' {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] (P : (I → L) → ℝ)
    (T : Finset I) : ∑ y, marginal P T y ^ 2
      = ∑ x, P x * ∑ x', P x' * ind (∀ r ∈ T, x' r = x r) := by
  convert marginal_sq P T

section
variable {R V L : Type} [Fintype R] [Fintype V] [Fintype L] [Nonempty L] {block : R → V}
  [∀ j, Fintype {i // block i = j}] {ν : ∀ j, ({i // block i = j} → L) → ℝ} {S : Sys R L} {d : ℝ}

/-- density of a block law on the words on all rows -/
def lift (block : R → V) [∀ j, Fintype {i // block i = j}] (ν : ∀ j, ({i // block i = j} → L) → ℝ)
    (d : ℝ) (j : V) (y : R → L) : ℝ :=
  (2 * d) ^ Fintype.card {i // block i = j} * ν j fun i => y i.1

lemma lift_E (hd : 0 < d) (hα : ∀ r t, S.α r t = 1 / (2 * d)) (j : V)
    (h : ({i // block i = j} → L) → ℝ) :
    S.E (fun y => lift block ν d j y * h fun i => y i.1) = ∑ z, ν j z * h z := by
  have h2 : 2 * d ≠ 0 := by positivity
  have h1 := S.E_restrict hα (e := fun i : {i // block i = j} => i.1) Subtype.val_injective
    fun z => (2 * d) ^ Fintype.card {i // block i = j} * ν j z * h z
  refine h1.trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have h3 : (1 / (2 * d)) ^ Fintype.card {i // block i = j}
      * (2 * d) ^ Fintype.card {i // block i = j} = 1 := by
    rw [← mul_pow, one_div_mul_cancel h2, one_pow]
  linear_combination ν j z * h z * h3

/-- the rows of `T` as rows of the block -/
def sb (block : R → V) (j : V) (T : Finset R) : Finset {i // block i = j} :=
  T.subtype fun i => block i = j

lemma mem_sb {j : V} {T : Finset R} {i : {i // block i = j}} :
    i ∈ sb block j T ↔ i.1 ∈ T := mem_subtype

lemma filter_sub {j : V} {T : Finset R} (hT : ∀ r ∈ T, block r = j) :
    T.filter (fun i => block i = j) = T := filter_eq_self.2 hT

lemma card_sb {j : V} {T : Finset R} (hT : ∀ r ∈ T, block r = j) :
    (sb block j T).card = T.card := by
  unfold sb; rw [card_subtype, filter_sub hT]

lemma prod_sb {j : V} {T : Finset R} (hT : ∀ r ∈ T, block r = j) (g : R → ℝ) :
    ∏ i : sb block j T, g i.1.1 = ∏ r ∈ T, g r := by
  rw [prod_coe_sort (sb block j T) fun i => g i.1]
  unfold sb
  rw [prod_subtype_eq_prod_filter, filter_sub hT]

lemma agree_sb {j : V} {T : Finset R} (hT : ∀ r ∈ T, block r = j) (x y : R → L) :
    (∀ r ∈ T, x r = y r) ↔ ∀ i ∈ sb block j T, x i.1 = y i.1 :=
  ⟨fun h i hi => h i.1 (mem_sb.1 hi), fun h r hr => h ⟨r, hT r hr⟩ (mem_sb.2 hr)⟩

/-- conditional means of the density are marginals -/
lemma lift_M (hd : 0 < d) (hα : ∀ r t, S.α r t = 1 / (2 * d)) {j : V} {T : Finset R}
    (hT : ∀ r ∈ T, block r = j) (y : R → L) : S.M T (lift block ν d j) y
      = (2 * d) ^ T.card * ∑ z, ν j z * ind (∀ i ∈ sb block j T, z i = y i.1) := by
  have h2 : 2 * d ≠ 0 := by positivity
  have h1 := S.E_pin' T y (lift block ν d j)
  have h0 : ∏ r ∈ T, S.α r (y r) = (1 / (2 * d)) ^ T.card := by
    rw [prod_congr rfl fun r _ => hα r (y r), prod_const]
  have h3 := lift_E (ν := ν) hd hα j fun z => ind (∀ i ∈ sb block j T, z i = y i.1)
  have h4 : (fun x : R → L => ind (∀ r ∈ T, x r = y r) * lift block ν d j x)
      = fun x => lift block ν d j x * ind (∀ i ∈ sb block j T, x i.1 = y i.1) := by
    funext x; rw [mul_comm, ind_congr (agree_sb hT x y)]
  rw [h4, h3, h0] at h1
  rw [h1, ← mul_assoc, ← mul_pow, mul_one_div_cancel h2, one_pow, one_mul]

/-- the weighted energy -/
lemma lift_en (hd : 0 < d) (hα : ∀ r t, S.α r t = 1 / (2 * d)) {j : V} {T : Finset R}
    (hT : ∀ r ∈ T, block r = j) (w : R → L → ℝ) : (1 / 2) ^ T.card * S.E (fun y =>
        S.M T (lift block ν d j) y ^ 2 * ∏ r ∈ T, w r (y r))
      = d ^ (sb block j T).card * ∑ y : sb block j T → L,
          marginal (ν j) (sb block j T) y ^ 2 * ∏ i : sb block j T, w i.1.1 (y i) := by
  have d0 : d ≠ 0 := hd.ne'
  have inj : Injective fun i : sb block j T => i.1.1 :=
    Subtype.val_injective.comp Subtype.val_injective
  have h1 := S.E_restrict hα inj
    fun u => ((2 * d) ^ T.card * marginal (ν j) (sb block j T) u) ^ 2
      * ∏ i : sb block j T, w i.1.1 (u i)
  have h2 : (fun y : R → L => S.M T (lift block ν d j) y ^ 2
      * ∏ r ∈ T, w r (y r)) = fun y => ((2 * d) ^ T.card
        * marginal (ν j) (sb block j T) fun i => y i.1.1) ^ 2
        * ∏ i : sb block j T, w i.1.1 (y i.1.1) := by
    funext y
    rw [lift_M hd hα hT, prod_sb hT fun r => w r (y r),
      ← marg_ind (ν j) (sb block j T) fun i => y i.1]
  beta_reduce at h1
  rw [h2, h1, Fintype.card_coe, card_sb hT, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have h3 : (1 / 2 : ℝ) ^ T.card * (1 / (2 * d)) ^ T.card * ((2 * d) ^ T.card) ^ 2 = d ^ T.card := by
    rw [← pow_mul, mul_comm T.card 2, pow_mul, ← mul_pow, ← mul_pow]
    congr 1; field_simp
  linear_combination (marginal (ν j) (sb block j T) u ^ 2 * ∏ i : sb block j T, w i.1.1 (u i)) * h3

/-- the system of a block law -/
def basOf {k : ℕ} {K δ : ℝ} (N : Net R V L) (hN : N.β = block) (hd : 0 < d)
    (hα : ∀ r t, S.α r t = 1 / (2 * d)) (θ : R → L → ℝ)
    (θ0 : ∀ r t, 0 ≤ θ r t) (θ1 : ∀ r t, θ r t ≤ 1)
    (size : ∀ v, (univ.filter fun r => block r = v).card ≤ k)
    (tot : ∀ r t, ((univ.filter fun q : R × L => N.X r t q.1 q.2).card : ℝ) ≤ θ r t * d)
    (deg : ∀ r t r', ((univ.filter fun q : R × L => N.X r t q.1 q.2 ∧ q.1 = r').card : ℝ) ≤ δ * d)
    (ν0 : ∀ j z, 0 ≤ ν j z) (ν1 : ∀ j, ∑ z, ν j z = 1)
    (uni : ∀ j (i : {i // block i = j}) a, ∑ z, ν j z * ind (z i = a) = 1 / (2 * d))
    (bd : ∀ j z, ν j z ≤ K * (1 / (2 * d)) ^ Fintype.card {i // block i = j})
    (en : ∀ j (T : Finset {i // block i = j}), T.Nonempty →
      d ^ T.card * ∑ y : T → L, marginal (ν j) T y ^ 2 * ∏ i : T, Wt (θ i.1.1 (y i)) ≤ 1387 / 2000) :
    Bas k K δ R V L :=
  have h2 : 0 < 2 * d := by positivity
  { N with
    S := S
    d := d
    d0 := hd
    θ := θ
    f := lift block ν d
    hα := hα
    θ0 := θ0
    θ1 := θ1
    size := by rw [hN]; exact size
    tot := tot
    deg := deg
    f0 := fun v y => mul_nonneg (by positivity) (ν0 _ _)
    fK := fun v y => by
      have h3 := mul_le_mul_of_nonneg_left (bd v fun i => y i.1)
        (by positivity : 0 ≤ (2 * d) ^ Fintype.card {i // block i = v})
      refine h3.trans (le_of_eq ?_)
      have h4 : (2 * d) ^ Fintype.card {i // block i = v}
          * (1 / (2 * d)) ^ Fintype.card {i // block i = v} = 1 := by
        rw [← mul_pow, mul_one_div_cancel h2.ne', one_pow]
      linear_combination K * h4
    f1 := fun v => by
      have h3 := lift_E (ν := ν) hd hα v fun _ => 1
      simp only [mul_one] at h3
      exact h3.trans (ν1 v)
    fd := fun v y y' h => by
      rw [hN] at h
      have : (fun i : {i // block i = v} => y i.1) = fun i => y' i.1 :=
        funext fun i => h i.1 (mem_filter.2 ⟨mem_univ _, i.2⟩)
      unfold lift; rw [this]
    marg := fun v r hr z => by
      rw [hN] at hr
      rw [lift_M hd hα fun i hi => by rw [mem_singleton.1 hi]; exact hr]
      have h3 : ∑ x, ν v x * ind (∀ i ∈ sb block v {r}, x i = z i.1) = 1 / (2 * d) := by
        rw [← uni v ⟨r, hr⟩ (z r)]
        refine sum_congr rfl fun x _ => ?_
        have e : (∀ i ∈ sb block v {r}, x i = z i.1) ↔ x ⟨r, hr⟩ = z r := by
          constructor
          · exact fun h => h ⟨r, hr⟩ (mem_sb.2 (mem_singleton_self r))
          · intro h i hi
            have h4 := mem_singleton.1 (mem_sb.1 hi)
            have h5 : i = ⟨r, hr⟩ := Subtype.ext h4
            rw [h5]; exact h
        rw [ind_congr e]
      rw [h3, card_singleton, pow_one, mul_one_div_cancel h2.ne']
    en := fun v T hT hne => by
      rw [hN] at hT
      have hT' : ∀ r ∈ T, block r = v := fun r hr => (mem_filter.1 (hT hr)).2
      have h3 := lift_en (ν := ν) hd hα hT' fun r t => Wt (θ r t)
      refine (le_of_eq h3).trans (en v _ ?_)
      obtain ⟨r, hr⟩ := hne
      exact ⟨⟨r, hT' r hr⟩, mem_sb.2 hr⟩ }

end

/-- **Theorem 7.1 of the paper for block laws, arbitrary finite types.** -/
theorem gen_law {k : ℕ} (k1 : 1 ≤ k) {K : ℝ} (K1 : 1 ≤ K) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (R V L : Type) [Fintype R] [Fintype V] [Fintype L] [Nonempty L] (N : Net R V L)
      [∀ j, Fintype {i // N.β i = j}] (S : Sys R L) (d : ℝ) (hd : 0 < d)
      (hα : ∀ r t, S.α r t = 1 / (2 * d)) (θ : R → L → ℝ)
      (ν : ∀ j, ({i // N.β i = j} → L) → ℝ),
      (∀ r t, 0 ≤ θ r t) → (∀ r t, θ r t ≤ 1) →
      (∀ v, (univ.filter fun r => N.β r = v).card ≤ k) →
      (∀ r t, ((univ.filter fun q : R × L => N.X r t q.1 q.2).card : ℝ) ≤ θ r t * d) →
      (∀ r t r', ((univ.filter fun q : R × L => N.X r t q.1 q.2 ∧ q.1 = r').card : ℝ) ≤ δ * d) →
      (∀ j z, 0 ≤ ν j z) → (∀ j, ∑ z, ν j z = 1) →
      (∀ j (i : {i // N.β i = j}) a, ∑ z, ν j z * ind (z i = a) = 1 / (2 * d)) →
      (∀ j z, ν j z ≤ K * (1 / (2 * d)) ^ Fintype.card {i // N.β i = j}) →
      (∀ j (T : Finset {i // N.β i = j}), T.Nonempty →
        d ^ T.card * ∑ y : T → L, marginal (ν j) T y ^ 2 * ∏ i : T, Wt (θ i.1.1 (y i))
          ≤ 1387 / 2000) →
      (∀ j (T : Finset {i // N.β i = j}), T.Nonempty →
        d ^ T.card * ∑ y : T → L, marginal (ν j) T y ^ 2 ≤ 1 / 2) →
      ∃ Λ : (R → L) → ℝ, (∀ z, 0 ≤ Λ z) ∧ ∑ z, Λ z = 1 ∧
        (∀ z, Λ z ≠ 0 → ∀ r r', ¬ N.X r (z r) r' (z r')) ∧
        (∀ z, Λ z ≠ 0 → ∀ j, ν j (fun i => z i.1) ≠ 0) ∧
        (∀ j (h : ({i // N.β i = j} → L) → ℝ), ∑ x, Λ x * h (fun i => x i.1) = ∑ z, ν j z * h z) ∧
        ∀ A : Finset R, A.Nonempty → d ^ A.card * ∑ y : A → L, marginal Λ A y ^ 2 ≤ 1 / 2 := by
  obtain ⟨δ, δ0, hδ⟩ := exact_law k1 K1
  refine ⟨δ, δ0, fun R V L _ _ _ _ N _ S d hd hα θ ν θ0 θ1 size tot deg ν0 ν1 uni bd en en' => ?_⟩
  obtain ⟨Λ, hΛ, hm⟩ := hδ R V L
    (basOf N rfl hd hα θ θ0 θ1 size tot deg ν0 ν1 uni bd en)
  have αp : ∀ r t, 0 < S.α r t := fun r t => by rw [hα]; positivity
  obtain ⟨l0, l1, l2, l3⟩ := hΛ
  replace hm : ∀ v (y : R → L),
      ∑ x, Λ x * ind (∀ r ∈ univ.filter (fun r => N.β r = v), x r = y r)
        = lift N.β ν d v y * ∏ r ∈ univ.filter (fun r => N.β r = v), S.α r (y r) := hm
  replace l3 : ∀ A : Finset R, (∃ r ∈ A, ∃ r' ∈ A, N.β r ≠ N.β r') →
      d ^ A.card * ∑ y, marginal Λ A y ^ 2 ≤ 1 / 2 := l3
  -- the law on a block
  have trans : ∀ v (h : ({i // N.β i = v} → L) → ℝ),
      ∑ x, Λ x * h (fun i => x i.1) = ∑ z, ν v z * h z := fun v h => by
    rw [← lift_E (ν := ν) hd hα v h]
    have hdep : Dep (univ.filter fun r => N.β r = v) (fun x : R → L => h fun i => x i.1) :=
      fun y y' h1 => by
        have : (fun i : {i // N.β i = v} => y i.1) = fun i => y' i.1 :=
          funext fun i => h1 i.1 (mem_filter.2 ⟨mem_univ _, i.2⟩)
        beta_reduce; rw [this]
    refine (S.dens_E αp Λ hdep).symm.trans ?_
    congr 1; funext y
    congr 1
    unfold Sys.dens
    rw [hm, mul_div_cancel_right₀ _ (prod_pos fun r _ => αp r _).ne']
  refine ⟨Λ, l0, l1, l2, fun z hz v h => ?_, trans, fun A hA => ?_⟩
  · have h1 := hm v z
    have h2 : 0 < ∑ x, Λ x * ind (∀ r ∈ univ.filter (fun r => N.β r = v), x r = z r) := by
      refine sum_pos' (fun x _ => mul_nonneg (l0 x) (ind_nonneg _)) ⟨z, mem_univ _, ?_⟩
      rw [ind_true fun _ _ => rfl, mul_one]
      exact lt_of_le_of_ne (l0 z) (Ne.symm hz)
    rw [h1] at h2; unfold lift at h2; rw [h, mul_zero, zero_mul] at h2; exact lt_irrefl _ h2
  · by_cases h : ∃ r ∈ A, ∃ r' ∈ A, N.β r ≠ N.β r'
    · exact l3 A h
    · push Not at h
      obtain ⟨r₀, hr₀⟩ := hA
      have hT : ∀ r ∈ A, N.β r = N.β r₀ := fun r hr => h r hr r₀ hr₀
      have h1 := en' (N.β r₀) (sb N.β (N.β r₀) A) ⟨⟨r₀, rfl⟩, mem_sb.2 hr₀⟩
      rw [card_sb hT, marginal_sq'] at h1
      rw [marginal_sq']
      refine le_trans (le_of_eq ?_) h1
      congr 1
      refine Eq.trans ?_ (trans (N.β r₀) fun x => ∑ x', ν (N.β r₀) x'
        * ind (∀ r ∈ sb N.β (N.β r₀) A, x' r = x r))
      refine sum_congr rfl fun x _ => ?_
      congr 1
      refine Eq.trans ?_ (trans (N.β r₀) fun x' =>
        ind (∀ r ∈ sb N.β (N.β r₀) A, x' r = x r.1))
      exact sum_congr rfl fun x' _ => by rw [ind_congr (agree_sb hT x' x)]

end
end Thick
