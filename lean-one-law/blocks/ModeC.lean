import ModeB

/-!
# Theorem 7.1 without exact marginals

`mode_law`: the words of a block have at least `1 - ω` and at most a constant times their given
probability, and sets of rows that meet two blocks have the energy bound.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
attribute [-instance] instDecidableEqProd

/-- what is claimed for the law of the process -/
structure Inp.MLaw {k : ℕ} {M₁ η₀ δ : ℝ} {R V L : Type*} [Fintype R] [Fintype V] [Fintype L]
    (I : Inp k M₁ η₀ δ R V L) (ω C : ℝ) (Λ : (R → L) → ℝ) : Prop where
  nn : ∀ z, 0 ≤ Λ z
  one : ∑ z, Λ z = 1
  ok : ∀ z, Λ z ≠ 0 → ∀ r r', ¬ I.X r (z r) r' (z r')
  lo : ∀ v y, (1 - ω) * (I.F v y * ∏ r ∈ univ.filter (fun r => I.β r = v), I.S.α r (y r))
    ≤ ∑ x, Λ x * ind (∀ r ∈ univ.filter (fun r => I.β r = v), x r = y r)
  up : ∀ v y, ∑ x, Λ x * ind (∀ r ∈ univ.filter (fun r => I.β r = v), x r = y r)
    ≤ C * (I.F v y * ∏ r ∈ univ.filter (fun r => I.β r = v), I.S.α r (y r))
  en : ∀ A : Finset R, (∃ r ∈ A, ∃ r' ∈ A, I.β r ≠ I.β r') →
    I.d ^ A.card * ∑ x, Λ x * ∑ x', Λ x' * ind (∀ r ∈ A, x' r = x r) ≤ 1 / 2

section
variable {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J] {P : Dat R V L J}
  {W : ℝ → ℝ} {Γ γ ε' : ℝ} {Λ : (R → L) → ℝ}

/-- the energy of a set of rows is at most a product over the blocks it meets -/
lemma Dat.FinalLaw.energy (H : P.FinalLaw W Γ γ ε' Λ) (Γ0 : 0 ≤ Γ) {d : ℝ} (d0 : 0 < d)
    (hα : ∀ r t, P.S.α r t = 1 / (2 * d)) (A : Finset R) (j : V → J)
    (hj : ∀ v ∈ A.image P.β, ∀ y, P.h v (j v) y
      = (1 / 2) ^ (A.filter fun r => P.β r = v).card * P.hh W v P.j₀ (A.filter fun r => P.β r = v) y)
    (z₀ : R → L) : d ^ A.card * ∑ x, Λ x * ∑ x', Λ x' * ind (∀ r ∈ A, x' r = x r)
      ≤ ∏ v ∈ A.image P.β, (Γ ^ 2 * Real.exp ε' ^ (A.filter fun r => P.β r = v).card
          * P.hh W v (j v) ∅ z₀) := by
  obtain ⟨B, hB⟩ : ∃ B, B = A.image P.β := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : V → Finset R, T = fun v => A.filter fun r => P.β r = v := ⟨_, rfl⟩
  have hT' : ∀ v, (A.filter fun r => P.β r = v) = T v := fun v => by rw [hT]
  simp only [hT', ← hB] at hj ⊢
  have sub : ∀ v, T v ⊆ P.Bl v := fun v r hr => by
    rw [hT] at hr; rw [mem_Bl]; exact (mem_filter.1 hr).2
  have cardA : A.card = ∑ v ∈ B, (T v).card := by
    rw [hT]; exact card_eq_sum_card_fiberwise fun r hr => by
      rw [hB]; exact mem_image_of_mem _ hr
  have hd : d ^ A.card = ∏ v ∈ B, d ^ (T v).card := by rw [cardA, prod_pow_eq_pow_sum]
  have inner : ∀ x, d ^ A.card * ∑ x', Λ x' * ind (∀ r ∈ A, x' r = x r)
      ≤ (Γ ^ B.card * ∏ v ∈ B, Real.exp ε' ^ (T v).card) * ∏ v ∈ B, P.h v (j v) x := fun x => by
    have h1 := H.up B (fun _ => P.j₀) T x sub
    have h2 : ∀ x', ∏ v ∈ B, (ind (∀ r ∈ T v, x' r = x r) * P.h v P.j₀ x')
        = ind (∀ r ∈ A, x' r = x r) := fun x' => by
      rw [prod_congr rfl fun v _ => by rw [P.hj v, mul_one], prod_ind]
      refine ind_congr ⟨fun h r hr => h (P.β r) ?_ r ?_, fun h v _ r hr => h r ?_⟩
      · rw [hB]; exact mem_image_of_mem _ hr
      · rw [hT]; exact mem_filter.2 ⟨hr, rfl⟩
      · rw [hT] at hr; exact (mem_filter.1 hr).1
    simp only [h2] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [hd, mul_assoc, mul_left_comm]
    congr 1
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun v hv => ?_
    rw [hj v hv, prod_congr rfl fun r _ => hα r (x r), prod_const, one_div (2 * d), mul_inv,
      mul_pow, one_div (2 : ℝ)]
    have : d ^ (T v).card * d⁻¹ ^ (T v).card = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ d0.ne', one_pow]
    linear_combination (P.hh W v P.j₀ (T v) x * Real.exp ε' ^ (T v).card * (2 : ℝ)⁻¹ ^ (T v).card)
      * this
  have outer := H.up B j (fun _ => ∅) z₀ fun v => empty_subset _
  have o2 : ∀ x : R → L, ∏ v ∈ B, (ind (∀ r ∈ (∅ : Finset R), x r = z₀ r) * P.h v (j v) x)
      = ∏ v ∈ B, P.h v (j v) x := fun x => prod_congr rfl fun v _ => by
    rw [ind_true (fun r hr => absurd hr (notMem_empty r)), one_mul]
  simp only [o2, card_empty, pow_zero, prod_empty, mul_one] at outer
  have c0 : 0 ≤ Γ ^ B.card * ∏ v ∈ B, Real.exp ε' ^ (T v).card :=
    mul_nonneg (by positivity) (prod_nonneg fun v _ => by positivity)
  calc d ^ A.card * ∑ x, Λ x * ∑ x', Λ x' * ind (∀ r ∈ A, x' r = x r)
      = ∑ x, Λ x * (d ^ A.card * ∑ x', Λ x' * ind (∀ r ∈ A, x' r = x r)) := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x, Λ x * ((Γ ^ B.card * ∏ v ∈ B, Real.exp ε' ^ (T v).card) * ∏ v ∈ B, P.h v (j v) x) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (inner x) (H.nn x)
    _ = (Γ ^ B.card * ∏ v ∈ B, Real.exp ε' ^ (T v).card) * ∑ x, Λ x * ∏ v ∈ B, P.h v (j v) x := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ ≤ (Γ ^ B.card * ∏ v ∈ B, Real.exp ε' ^ (T v).card)
          * (Γ ^ B.card * ∏ v ∈ B, P.hh W v (j v) ∅ z₀) := mul_le_mul_of_nonneg_left outer c0
    _ = _ := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const]; ring

/-- the words of one block from above -/
lemma Dat.FinalLaw.words (H : P.FinalLaw W Γ γ ε' Λ) (v : V) (y : R → L) {η₀ E : ℝ} {k : ℕ}
    (η00 : 0 < η₀) (hν : P.ν v y = 0 ∨ η₀ ≤ P.ν v y) (Γ0 : 0 ≤ Γ)
    (hW : ∀ r t, 0 ≤ W (P.θ r t) ∧ W (P.θ r t) ≤ 3) (hk : (P.Bl v).card ≤ k)
    (hE : Real.exp ε' ^ (P.Bl v).card ≤ E) : ∑ x, Λ x * ind (∀ r ∈ P.Bl v, x r = y r)
      ≤ Γ * E * 3 ^ k * (1 + 1 / η₀) * (P.ν v y * ∏ r ∈ P.Bl v, P.S.α r (y r)) := by
  have α0 : 0 ≤ ∏ r ∈ P.Bl v, P.S.α r (y r) := prod_nonneg fun r _ => P.S.α0 _ _
  rcases hν with h | h
  · rw [h, zero_mul, mul_zero]
    refine le_of_eq (sum_eq_zero fun x _ => ?_)
    by_cases h1 : ∀ r ∈ P.Bl v, x r = y r
    · have : Λ x = 0 := by
        by_contra h2
        exact H.den x h2 v (by rw [P.νd v x y h1]; exact h)
      rw [this, zero_mul]
    · rw [ind_false h1, mul_zero]
  · have h1 := H.up {v} (fun _ => P.j₀) P.Bl y fun _ => Subset.rfl
    simp only [prod_singleton, card_singleton, pow_one, P.hj, mul_one] at h1
    refine h1.trans ?_
    have Mf : ∀ b, P.S.M (P.Bl v) (fun y => P.f b v y * P.h v P.j₀ y) y = P.f b v y := fun b => by
      unfold M
      rw [← P.S.E_const (P.f b v y)]
      congr 1; funext z
      rw [P.hj]; beta_reduce; rw [mul_one]
      exact P.fd b v _ _ fun r hr => piecewise_eq_of_mem _ _ _ hr
    have ξ0 := P.a.ξ0 (P.Bl v).card
    have ξ1 : P.a.ξ (P.Bl v).card ≤ 1 := P.a.ξ1 _ (P.size v)
    have three : (1 : ℝ) ≤ 3 := by norm_num
    have w1 : ∏ r ∈ P.Bl v, W (P.θ r (y r)) ≤ 3 ^ k := by
      refine le_trans ?_ (pow_le_pow_right₀ three hk)
      rw [← prod_const]
      exact prod_le_prod₀ (fun r _ => (hW _ _).1) fun r _ => (hW _ _).2
    have w2 : (3 : ℝ) ^ (P.Bl v).card ≤ 3 ^ k := pow_le_pow_right₀ three hk
    have g : ∀ b, 0 ≤ P.pm b v * (P.f b v y + P.a.ξ (P.Bl v).card) := fun b =>
      mul_nonneg (P.pm0 _ _) (add_nonneg (P.f0 _ _ _) ξ0)
    have h2 : P.hh W v P.j₀ (P.Bl v) y ≤ 3 ^ k * (1 + 1 / η₀) * P.ν v y := by
      unfold hh
      rw [Mf, Mf]
      have a1 := mul_le_mul_of_nonneg_left w1 (g true)
      have a2 := mul_le_mul_of_nonneg_left w2 (g false)
      have a3 : P.pm true v * (P.f true v y + P.a.ξ (P.Bl v).card)
          + P.pm false v * (P.f false v y + P.a.ξ (P.Bl v).card) ≤ (1 + 1 / η₀) * P.ν v y := by
        have e : P.pm true v * (P.f true v y + P.a.ξ (P.Bl v).card)
          + P.pm false v * (P.f false v y + P.a.ξ (P.Bl v).card)
            = P.ν v y + P.a.ξ (P.Bl v).card := by
          unfold ν; linear_combination P.a.ξ (P.Bl v).card * P.pm1 v
        have h3 : 1 ≤ 1 / η₀ * P.ν v y := by
          rw [one_div_mul_eq_div, le_div_iff₀ η00, one_mul]; exact h
        rw [e]; linarith
      have a4 := mul_le_mul_of_nonneg_right a3 (by positivity : (0 : ℝ) ≤ 3 ^ k)
      linarith
    have ν0 := P.ν0 v y
    have h4 : 0 ≤ 3 ^ k * (1 + 1 / η₀) * P.ν v y := by positivity
    have h5 := mul_le_mul h2 (mul_le_mul_of_nonneg_right hE α0)
      (mul_nonneg (by positivity) α0) h4
    refine (mul_le_mul_of_nonneg_left h5 Γ0).trans (le_of_eq (by ring))

end

/-- **The process.** -/
theorem mode_law {k : ℕ} (k1 : 1 ≤ k) {M₁ η₀ ω : ℝ} (M1 : 1 ≤ M₁) (η00 : 0 < η₀) (η01 : η₀ ≤ 1)
    (ω0 : 0 < ω) (ω1 : ω ≤ 1) : ∃ δ : ℝ, 0 < δ ∧
      ∀ (R V L : Type) [Fintype R] [Fintype V] [Fintype L] (I : Inp k M₁ η₀ δ R V L),
        ∃ Λ, I.MLaw ω (4 * 3 ^ k * (1 + 1 / η₀)) Λ := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast k1
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  obtain ⟨w, hw⟩ : ∃ w, w = ω / 10000 := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have w1 : w ≤ 1 / 10000 := by rw [hw]; linarith
  have w2 : 2 * w ≤ ω := by rw [hw]; linarith
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / (2000 * 3 ^ k * (M₁ + 1)) := ⟨_, rfl⟩
  have M0 : 0 < M₁ + 1 := by linarith
  have η0 : 0 < η := by rw [hη]; positivity
  have η2 : 2 * 3 ^ k * η * (M₁ + 1) ≤ 1 / 1000 := by
    rw [hη]; refine le_of_eq ?_; field_simp; norm_num
  have η3 : 2 ^ (k + 1) * η ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ k ≤ 3 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h2 : 2 * 2 ^ k * η ≤ 2 * 3 ^ k * η := by gcongr
    have h3 : 2 * 3 ^ k * η * 1 ≤ 2 * 3 ^ k * η * (M₁ + 1) := by gcongr; linarith
    rw [pow_succ]; linarith
  obtain ⟨δ, δ0, hδ⟩ := core k1 M1 η00 η01 η0 η3 w0 (by linarith)
  refine ⟨δ, δ0, fun R V L _ _ _ I => ?_⟩
  obtain ⟨P, Λ, p1, p2, p3, p4, p5, p6, p7, H⟩ := hδ R V L I
  have hβ : P.β = I.β := congrArg Net.β p1
  have hBl : ∀ v, P.Bl v = univ.filter fun r => I.β r = v := fun v => by
    unfold Dat.Bl; rw [hβ]
  have hν : ∀ v, P.ν v = I.F v := fun v => funext (p4 v)
  have hk : ∀ v, (P.Bl v).card ≤ k := fun v => by rw [hBl]; exact I.size v
  have Γ0 : 0 ≤ (1 + w) ^ 2 := by positivity
  have hW := fun r t => Wz_bounds k1 (P.θ0 r t) (P.θ1 r t)
  have Γ1 : (1 + w) ^ 2 ≤ 2 := by nlinarith
  refine ⟨Λ, H.nn, H.one, fun z hz r r' h => H.ok z hz r r' ?_, fun v y => ?_, fun v y => ?_,
    fun A hA => ?_⟩
  · have : P.toNet.X r (z r) r' (z r') := by rw [p1]; exact h
    exact this
  · rw [← hBl, ← hν, ← p2]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (H.lo v y)
    · have h1 : w / k ≤ w := div_le_self w0.le k1'
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - w)
      nlinarith
    · exact mul_nonneg (P.ν0 _ _) (prod_nonneg fun r _ => P.S.α0 _ _)
  · have h1 := H.words v y η00 (by rw [hν]; exact I.Fη v y) Γ0
      (fun r t => ⟨by linarith [(hW r t).1], by linarith [(hW r t).2]⟩) (hk v)
      (ew_bound k1 w0.le w1 (hk v)).2
    rw [← hBl, ← hν, ← p2]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have h2 : (1 + w) ^ 2 * (1 + 2 * w) ≤ 4 := by nlinarith
      have h3 : 0 ≤ (3 : ℝ) ^ k * (1 + 1 / η₀) := by positivity
      have := mul_le_mul_of_nonneg_right h2 h3
      linarith
    · exact mul_nonneg (P.ν0 _ _) (prod_nonneg fun r _ => P.S.α0 _ _)
  · obtain ⟨r, hr, r', hr', hne⟩ := hA
    have hex : ∃ z₀ : R → L, True := by
      by_contra h
      push Not at h
      have : ∑ z, Λ z = 0 := sum_eq_zero fun z _ => absurd trivial (by simpa using h z)
      linarith [H.one]
    obtain ⟨z₀, -⟩ := hex
    have hsub : ∀ v, (A.filter fun r => P.β r = v) ⊆ P.Bl v := fun v r hr => by
      rw [Dat.mem_Bl]; exact (mem_filter.1 hr).2
    have hj : ∀ v, ∃ j, v ∈ A.image P.β → ∀ y, P.h v j y
        = (1 / 2) ^ (A.filter fun r => P.β r = v).card
          * P.hh (Wz (1 / (1000 * k))) v P.j₀ (A.filter fun r => P.β r = v) y := fun v => by
      by_cases hv : v ∈ A.image P.β
      · obtain ⟨r, hr, h⟩ := mem_image.1 hv
        obtain ⟨j, hj⟩ := p6 v _ (hsub v) ⟨r, mem_filter.2 ⟨hr, h⟩⟩
        exact ⟨j, fun _ => hj⟩
      · exact ⟨P.j₀, fun h => absurd h hv⟩
    choose j hj using hj
    refine (H.energy Γ0 I.d0 (fun r t => by rw [p2]; exact I.hα r t) A j hj z₀).trans ?_
    have factor : ∀ v ∈ A.image P.β, 0 ≤ ((1 + w) ^ 2) ^ 2
        * Real.exp (w / k) ^ (A.filter fun r => P.β r = v).card
        * P.hh (Wz (1 / (1000 * k))) v (j v) ∅ z₀ ∧ ((1 + w) ^ 2) ^ 2
        * Real.exp (w / k) ^ (A.filter fun r => P.β r = v).card
        * P.hh (Wz (1 / (1000 * k))) v (j v) ∅ z₀ ≤ 7071 / 10000 := fun v hv => by
      have hcard := (card_le_card (hsub v)).trans (hk v)
      have hne' : (A.filter fun r => P.β r = v).Nonempty := by
        obtain ⟨r, hr, h⟩ := mem_image.1 hv
        exact ⟨r, mem_filter.2 ⟨hr, h⟩⟩
      have h1 := P.block_mean k1 M1 η0.le η2 w0.le w1 p7 v (hk v)
        (fun y => by rw [hν]; exact I.FM v y) (p5 v) hcard
        (by rw [hν, p2, p3]
            exact I.en v _ (fun r hr => by rw [← hBl]; exact hsub v hr) hne') (hj v hv) z₀
      have h2 := ew_bound k1 w0.le w1 hcard
      have h3 : 0 ≤ P.hh (Wz (1 / (1000 * k))) v (j v) ∅ z₀ :=
        le_trans (P.S.M_nonneg (fun y => mul_nonneg (P.ν0 _ _) (P.h0 _ _ _)) _ _)
          (P.M_le_hh (fun θ h0 h1 => (Wz_bounds k1 h0 h1).1) v (j v) ∅ z₀)
      have h4 : ((1 + w) ^ 2) ^ 2 ≤ 1 + 5 * w := by
        have : (1 + w) ^ 2 ≤ 1 + 21 / 10 * w := by nlinarith
        refine (pow_le_pow_left₀ Γ0 this 2).trans ?_
        nlinarith
      refine ⟨by positivity, ?_⟩
      have h5 := mul_le_mul h4 h2.2 (by linarith [h2.1]) (by linarith)
      have h6 : (1 + 5 * w) * (1 + 2 * w) ≤ 1001 / 1000 := by nlinarith
      have h7 := mul_le_mul (h5.trans h6) h1 h3 (by norm_num)
      linarith
    have hcard : 2 ≤ (A.image P.β).card := by
      rw [← hβ] at hne
      exact one_lt_card.2 ⟨P.β r, mem_image_of_mem _ hr, P.β r', mem_image_of_mem _ hr', hne⟩
    calc _ ≤ ∏ v ∈ A.image P.β, (7071 / 10000 : ℝ) :=
          prod_le_prod₀ (fun v hv => (factor v hv).1) fun v hv => (factor v hv).2
      _ = (7071 / 10000 : ℝ) ^ (A.image P.β).card := prod_const _
      _ ≤ (7071 / 10000 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
      _ ≤ 1 / 2 := by norm_num

end
end Thick
