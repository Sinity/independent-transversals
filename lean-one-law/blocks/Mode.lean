import Glue
import Main

/-!
# The law of the process

`core`: one law for all `d`, the constant `δ` depends only on `k, M₁, η₀, η, ω`.
`mode_law`: the bounds for the words of one block and the energy of sets that meet two blocks.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
open scoped Classical
noncomputable section
attribute [-instance] instDecidableEqProd

lemma Dat.FinalLaw.weaken {R V L J : Type*} [Fintype R] [Fintype V] [Fintype L] [Fintype J]
    {P : Dat R V L J} {W : ℝ → ℝ} {Γ Γ' γ γ' ε' : ℝ} {Λ : (R → L) → ℝ} (H : P.FinalLaw W Γ γ ε' Λ)
    (hW : ∀ r t, 0 ≤ W (P.θ r t)) (Γ0 : 0 ≤ Γ) (hΓ : Γ ≤ Γ') (hγ : γ' ≤ γ) (ε1 : ε' ≤ 1) :
    P.FinalLaw W Γ' γ' ε' Λ := by
  refine ⟨H.nn, H.one, H.ok, H.den, fun B j T z hT => (H.up B j T z hT).trans ?_,
    fun v y => le_trans ?_ (H.lo v y)⟩
  · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Γ0 hΓ _) (prod_nonneg fun v _ => ?_)
    have A0 : ∀ b, 0 ≤ P.S.M (T v) (fun y => P.f b v y * P.h v (j v) y) z := fun b =>
      P.S.M_nonneg (fun y => mul_nonneg (P.f0 _ _ _) (P.h0 _ _ _)) _ _
    have ξ0 := P.a.ξ0 (P.Bl v).card
    refine mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (P.pm0 _ _) (add_nonneg (A0 _) ξ0))
      (prod_nonneg fun r _ => hW _ _)) (mul_nonneg (mul_nonneg (P.pm0 _ _) (add_nonneg (A0 _) ξ0))
      (by positivity))) (mul_nonneg (by positivity) (prod_nonneg fun r _ => P.S.α0 _ _))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ (by linarith))
      (mul_nonneg (P.ν0 _ _) (prod_nonneg fun r _ => P.S.α0 _ _))

/-- **One law for all `d`.** -/
theorem core {k : ℕ} {M₁ η₀ η ω : ℝ} (k1 : 1 ≤ k) (M1 : 1 ≤ M₁) (η00 : 0 < η₀) (η01 : η₀ ≤ 1)
    (η0 : 0 < η) (hη : 2 ^ (k + 1) * η ≤ 1 / 2) (ω0 : 0 < ω) (ω1 : ω ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (R V L : Type) [Fintype R] [Fintype V] [Fintype L],
      ∀ I : Inp k M₁ η₀ δ R V L, ∃ (P : Dat R V L (Finset (Fin k))) (Λ : (R → L) → ℝ),
        P.toNet = I.toNet ∧ P.S = I.S ∧ P.θ = I.θ ∧ (∀ v y, P.ν v y = I.F v y) ∧
        (∀ v, P.pm false v ≤ 2 ^ (k + 1) * η) ∧
        (∀ v, ∀ T ⊆ P.Bl v, T.Nonempty → ∃ j, ∀ y,
          P.h v j y = (1 / 2) ^ T.card * P.hh (Wz (1 / (1000 * k))) v P.j₀ T y) ∧
        (∀ n ≤ k, P.a.ξ n ≤ ω) ∧
        P.FinalLaw (Wz (1 / (1000 * k))) ((1 + ω) ^ 2) (1 - ω) (ω / k) Λ := by
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k0 : (0 : ℝ) < k := by linarith
  have k2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
  have k3 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have η1 : η ≤ 1 / 2 := (le_mul_of_one_le_left η0.le k2).trans hη
  have K1 : 1 ≤ M₁ / η := by rw [le_div_iff₀ η0]; linarith
  have H1 : 1 ≤ 2 ^ k * (M₁ + 1) := one_le_mul_of_one_le_of_one_le k3 (by linarith)
  have ζ1 : (1 : ℝ) / (1000 * k) ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨N, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := nm_ex k1 K1 H1 η0 (by linarith)
    (mul_pos η0 η00) (mul_le_of_le_one_right η0.le η01) (by positivity : (0 : ℝ) < 1 / (1000 * k))
    ζ1 ω0 ω1
  have ω2 : ω / k ≤ 1 := by rw [div_le_one k0]; linarith
  obtain ⟨q₁, q11, hq₁⟩ := hn_ex k (Fintype.card (Option (Bool × Finset (Fin k))))
    (one_le_mul_of_one_le_of_one_le K1 H1) (div_pos ω0 k0) ω2
  obtain ⟨q₂, q21, hq₂⟩ := rare_ex N (Fintype.card (Finset (Fin k))) ω0 ω1
  have lam0 := N.lam0
  have Nζ0 := N.ζ0
  obtain ⟨q, hq⟩ : ∃ q, q = q₁ + q₂ + 10 / N.lam + 200 / N.ζ := ⟨_, rfl⟩
  have a1 : 0 < 10 / N.lam := by positivity
  have a2 : 0 < 200 / N.ζ := by positivity
  have q1 : 1 ≤ q := by linarith
  have q0 : 0 < q := by linarith
  have q4 : 1 ≤ q ^ 4 := one_le_pow₀ q1
  have q3 : 1 ≤ q ^ 3 := one_le_pow₀ q1
  refine ⟨1 / (2 * q ^ 4), by positivity, fun R V L _ _ _ I => ?_⟩
  by_cases hd : I.d < q ^ 4
  · -- no conflicts
    obtain ⟨P, p1, p2, p3, p4, p5, p6, p7⟩ := dat_ex k1 M1 η00 η01 η0 hη I
      (N.cst (q ^ 4) (2 * q ^ 3) q4 (by positivity)) n1 n2 n3 n4 n5 n6
    have hζ : P.a.ζ = 1 / (1000 * k) := by rw [p1]; exact n6
    have hX : ∀ r t r' t', ¬ P.X r t r' t' := fun r t r' t' h => by
      have h1 := I.deg r t r'
      have h2 : I.X r t r' t' := by
        have : P.toNet.X r t r' t' := h
        rwa [p2] at this
      have h3 : 1 / (2 * q ^ 4) * I.d < 1 := by
        rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
      have h4 : 0 < (univ.filter fun q : R × L => I.X r t q.1 q.2 ∧ q.1 = r').card :=
        card_pos.2 ⟨(r', t'), mem_filter.2 ⟨mem_univ _, h2, rfl⟩⟩
      have h5 : (1 : ℝ) ≤ ((univ.filter fun q : R × L => I.X r t q.1 q.2 ∧ q.1 = r').card : ℝ) := by
        exact_mod_cast h4
      linarith
    obtain ⟨Λ, hΛ⟩ := P.small hX (W := Wz (1 / (1000 * k)))
      (fun θ h0 h1 => (Wz_bounds k1 h0 h1).1) (Γ := (1 + ω) ^ 2) (γ := 1 - ω) (ε' := ω / k)
      (one_le_pow₀ (by linarith)) (by linarith) (by linarith) (by positivity) ω2
    rw [show (N.cst (q ^ 4) (2 * q ^ 3) q4 (by positivity)).ζ = 1 / (1000 * k) from n6] at p7
    exact ⟨P, Λ, p2, p3, p4, p5, p6, p7,
      fun n hn => by rw [p1]; exact n7 n hn, hΛ⟩
  · push Not at hd
    -- halve down to `q ^ 4 ≤ D ≤ 2 q ^ 4`
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, q ^ 4 * 2 ^ m ≤ I.d ∧ I.d < q ^ 4 * 2 ^ (m + 1) := by
      have hex : ∃ m : ℕ, I.d < q ^ 4 * 2 ^ m := by
        obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt I.d (one_lt_two : (1 : ℝ) < 2)
        exact ⟨m, hm.trans_le (le_mul_of_one_le_left (by positivity) q4)⟩
      have h1 := Nat.find_spec hex
      have h2 : Nat.find hex ≠ 0 := fun h => by rw [h, pow_zero, mul_one] at h1; linarith
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h2
      refine ⟨m, ?_, by rw [hm] at h1; exact h1⟩
      have := Nat.find_min hex (m := m) (by omega)
      push Not at this; exact this
    have two0 : (0 : ℝ) < 2 ^ m := by positivity
    obtain ⟨D, hD⟩ : ∃ D, D = I.d / 2 ^ m := ⟨_, rfl⟩
    have D1 : q ^ 4 ≤ D := by rw [hD, le_div_iff₀ two0]; exact hm1
    have D2 : D ≤ 2 * q ^ 4 := by
      rw [hD, div_le_iff₀ two0]; rw [pow_succ (2 : ℝ) m] at hm2; linarith
    have dD : I.d = D * 2 ^ m := by rw [hD, div_mul_cancel₀ _ two0.ne']
    have D1' : 1 ≤ D := q4.trans D1
    have D0 : 0 < D := by linarith
    have l0 : 0 ≤ 2 * q ^ 3 := by positivity
    obtain ⟨C, hC⟩ := hq₂ q (by linarith) D D1 D2 D1' l0
    obtain ⟨h, h1, h2, h3, h4⟩ := hq₁ q (by linarith) D D1 D2
    obtain ⟨P, p1, p2, p3, p4, p5, p6, p7⟩ := dat_ex k1 M1 η00 η01 η0 hη I
      (N.cst D (2 * q ^ 3) D1' l0) n1 n2 n3 n4 n5 n6
    obtain ⟨a, ha⟩ : ∃ a, a = N.cst D (2 * q ^ 3) D1' l0 := ⟨_, rfl⟩
    have b1 : a.k = k := by rw [ha]; exact n1
    have b2 : a.K = M₁ / η := by rw [ha]; exact n2
    have b3 : a.H = 2 ^ k * (M₁ + 1) := by rw [ha]; exact n3
    have b6 : a.ζ = 1 / (1000 * k) := by rw [ha]; exact n6
    have bl : a.lam = N.lam := by rw [ha]; rfl
    have bζ : a.ζ = N.ζ := by rw [ha]; rfl
    have bD : a.D = D := by rw [ha]; rfl
    have bL : a.l = 2 * q ^ 3 := by rw [ha]; rfl
    have hT : (N.cst D (2 * q ^ 3) D1' l0).T = N.T := rfl
    have hG : ∃ C' : a.Rare (Fintype.card (Finset (Fin k))),
        C'.Q ^ (a.T + 1) * Real.exp (48 * a.k * (a.K' + 1) * a.p) ≤ (1 + ω) ^ 2 := by
      subst ha
      refine ⟨C, ?_⟩
      have e : Real.exp (48 * N.k * (N.K' + 1) * N.p) ≤ 1 + ω := n8
      have e' := mul_le_mul hC e (Real.exp_pos _).le (by linarith)
      rw [← pow_two] at e'
      exact e'
    have hg : 1 - ω ≤ (1 - a.ε) * ((1 - 4 * a.k * a.ε) ^ a.k
        * (1 - 10 * a.k ^ 2 * a.ε ^ 2) ^ a.T) := by subst ha; exact n9
    have hξ : ∀ n ≤ k, a.ξ n ≤ ω := by subst ha; exact n7
    rw [← ha] at p1 p7
    subst p1
    have hN : ∃ h : HN P.a.k (Fintype.card (Option (Bool × Finset (Fin k)))) (P.a.K * P.a.H) P.a.D,
        h.η = ω / k ∧ h.δ = 1 / (2 * q ^ 4) ∧ h.g 0 = q ^ 3 ∧ h.e 0 = 10 / q := by
      rw [b1, b2, b3, bD]; exact ⟨h, h1, h2, h3, h4⟩
    obtain ⟨h', h1', h2', h3', h4'⟩ := hN
    obtain ⟨C', hC'⟩ := hG
    have PX : ∀ r t r' t', P.X r t r' t' ↔ I.X r t r' t' := fun r t r' t' => by
      have : P.toNet.X r t r' t' ↔ I.toNet.X r t r' t' := by rw [p2]
      exact this
    have qq : q ^ 4 = q * q ^ 3 := by ring
    obtain ⟨Λ, hΛ⟩ := P.big C' h' m (d := I.d) (by
        rw [h4', bl, div_le_iff₀ q0]
        have : 10 / N.lam ≤ q := by linarith [a2]
        rwa [div_le_iff₀ lam0, mul_comm] at this)
      (by
        rw [h2', h3', bD, bL, one_div_mul_eq_div]
        have : D / (2 * q ^ 4) ≤ 1 := by rw [div_le_one (by positivity)]; exact D2
        linarith)
      (by
        rw [h3', bD, bζ]
        have h5 : 200 / N.ζ ≤ q := by linarith [a1]
        rw [div_le_iff₀ Nζ0] at h5
        have h6 : N.ζ / 200 * q ^ 4 ≤ N.ζ / 200 * D := mul_le_mul_of_nonneg_left D1 (by positivity)
        have h7 : 200 * q ^ 3 ≤ q * N.ζ * q ^ 3 := mul_le_mul_of_nonneg_right h5 (by positivity)
        rw [qq] at h6
        linarith)
      (by rw [bD]; exact dD) (fun r t => by rw [p3]; exact I.hα r t)
      (fun r t => by rw [p4]; simp only [PX]; exact I.tot r t)
      (fun r t r' => by rw [h2']; simp only [PX]; exact I.deg r t r')
      (by unfold Dat.gm; linarith)
    rw [b6, h1'] at hΛ
    rw [b6] at p7
    refine ⟨P, Λ, p2, p3, p4, p5, p6, p7, hξ, hΛ.weaken (fun r t => ?_) ?_ hC' hg ω2⟩
    · linarith [(Wz_bounds k1 (P.θ0 r t) (P.θ1 r t)).1]
    · unfold Dat.Gm
      have : 0 ≤ C'.Q := by linarith [C'.Q1]
      positivity

end
end Thick
