import Pointwise.Process

/-!
# The law with tilted rows

The random lists of `sublists` followed by the law of `process`. The rows of the resulting law have
the probabilities `(1 + γ h) / (2 d)` up to a small part of `γ`, and two or more labels satisfy the
bound (3). Here `γ = 1 / 10000`.
-/

set_option linter.unusedSectionVars false

namespace Pointwise
open Finset Function
open scoped Classical
noncomputable section

/-- the size of the tilt -/
def gam : ℝ := 1 / 10000

/-- `2 ln 2 < √2` with room for the errors -/
lemma base_num {ω G₀ : ℝ} (hω : ω = 1 / 200000)
    (hG : G₀ = (1 + 2 * (8 * gam)) * Real.log 2 + ω) :
    (1 + 4 * gam) * ((1 + 3 * gam) * (2 * G₀)) ≤ √2 := by
  have h1 := Real.log_two_lt_d9
  refine Real.le_sqrt_of_sq_le ?_
  have h2 : G₀ ≤ 0.6943 := by rw [hG, hω]; unfold gam; linarith
  have h3 : 0 ≤ G₀ := by
    rw [hG, hω]; unfold gam
    have := Real.log_nonneg (one_le_two (α := ℝ)); linarith
  have h4 : (1 + 4 * gam) * ((1 + 3 * gam) * (2 * G₀)) ≤ 1.39 := by unfold gam; linarith
  have h5 : 0 ≤ (1 + 4 * gam) * ((1 + 3 * gam) * (2 * G₀)) := by unfold gam; positivity
  nlinarith

/-- the bound for `n + 1 ≥ 2` labels -/
lemma many_num {G₀ M D L d B : ℝ} {n : ℕ} (hn : 1 ≤ n) (M0 : 0 < M) (d0 : 0 < d)
    (hD : M ≤ D) (hL : (2 - gam) * M ≤ L) (B0 : 0 ≤ B) (hB : B ≤ 1 + 3 * gam) (G0 : 0 ≤ G₀)
    (base : (1 + 4 * gam) * ((1 + 3 * gam) * (2 * G₀)) ≤ √2) :
    G₀ ^ n / (L * D ^ n) * (B * (M / d)) ^ (n + 1) ≤ √2 ^ n / (2 * d) ^ (n + 1) := by
  have g1 : 0 < 2 - gam := by unfold gam; norm_num
  have g0 : 0 < gam := by unfold gam; norm_num
  have D0 : 0 < D := by linarith
  have L0 : 0 < L := (mul_pos g1 M0).trans_le hL
  have h1 : G₀ ^ n / (L * D ^ n) ≤ G₀ ^ n / ((2 - gam) * M * M ^ n) := by gcongr
  have h2 : (B * (M / d)) ^ (n + 1) ≤ ((1 + 3 * gam) * (M / d)) ^ (n + 1) := by gcongr
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
  have e : G₀ ^ n / ((2 - gam) * M * M ^ n) * ((1 + 3 * gam) * (M / d)) ^ (n + 1)
      = (1 + 3 * gam) * (2 / (2 - gam)) * ((1 + 3 * gam) * (2 * G₀)) ^ n / (2 * d) ^ (n + 1) := by
    simp only [mul_pow, div_pow, pow_succ]
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h3 : (1 + 3 * gam) * (2 / (2 - gam)) ≤ 1 + 4 * gam := by unfold gam; norm_num
  have h4 : 1 + 4 * gam ≤ (1 + 4 * gam) ^ n := le_self_pow₀ (by linarith) (by omega)
  calc _ ≤ (1 + 4 * gam) ^ n * ((1 + 3 * gam) * (2 * G₀)) ^ n := by
        gcongr; exact h3.trans h4
    _ = ((1 + 4 * gam) * ((1 + 3 * gam) * (2 * G₀))) ^ n := (mul_pow _ _ _).symm
    _ ≤ _ := by gcongr

/-- the factors in the bounds for one label: `t = 4 / cr M` -/
lemma one_num {M L U d c t e : ℝ} (M0 : 10 ^ 9 ≤ M) (d0 : 0 < d) (c0 : 0 ≤ c) (c2 : c ≤ 2)
    (t0 : 0 ≤ t) (t1 : t ≤ 1 / 1000000) (hL : L = 2 * M * (1 - t)) (hU : U = 2 * M * (1 + t))
    (he : e ≤ 1 + 4 / M) :
    (1 + 1 / 200000) / L * (e * (M / d) * c) ≤ c / (2 * d) + gam / 4 / (2 * d) ∧
      c / (2 * d) - gam / 4 / (2 * d) ≤ (1 - 1 / 200000) / U * ((1 - 6 / M) * (M / d) * c) := by
  have Mp : 0 < M := by linarith
  have i1 : 1 / M ≤ 1 / 10 ^ 9 := one_div_le_one_div_of_le (by norm_num) M0
  have i0 : 0 < 1 / M := by positivity
  have t2 : 0 < 1 - t := by linarith
  have he' : e ≤ 1 + 1 / 1000000 := by
    have : 4 / M = 4 * (1 / M) := by ring
    rw [this] at he; linarith
  constructor
  · have h1 : (1 + 1 / 200000) / L * (e * (M / d) * c)
        = (1 + 1 / 200000) * e / (1 - t) * c / (2 * d) := by rw [hL]; field_simp
    rw [h1, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have h2 : (1 + 1 / 200000) * e / (1 - t) ≤ 1 + gam / 8 := by
      rw [div_le_iff₀ t2]; unfold gam; nlinarith
    calc _ ≤ (1 + gam / 8) * c := mul_le_mul_of_nonneg_right h2 c0
      _ ≤ _ := by unfold gam; linarith
  · have h1 : (1 - 1 / 200000) / U * ((1 - 6 / M) * (M / d) * c)
        = (1 - 1 / 200000) * (1 - 6 * (1 / M)) / (1 + t) * c / (2 * d) := by
      rw [hU]; field_simp
    rw [h1, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have h2 : 1 - gam / 8 ≤ (1 - 1 / 200000) * (1 - 6 * (1 / M)) / (1 + t) := by
      rw [le_div_iff₀ (by linarith)]; unfold gam; nlinarith
    calc _ ≤ (1 - gam / 8) * c := by unfold gam; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 c0

theorem tilted : ∃ M₀ : ℝ, 8 ≤ M₀ ∧ ∀ {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] (G : SimpleGraph (ι × α)), (∀ r a b, ¬ G.Adj (r, a) (r, b)) →
    ∀ (d J : ℕ) (M : ℝ), M₀ ≤ M → M < 2 * M₀ → (d : ℝ) = 2 ^ (J + 1) * M →
    Fintype.card α = 2 * d → (∀ u, deg G (fun _ => univ) u ≤ d) →
    (∀ u r, ldeg G (fun _ => univ) u r ≤ 1 / (2 * M₀) * d) →
    ∀ h : ι × α → ℝ, (∀ v, |h v| ≤ 2) → (∀ r, ∑ a, h (r, a) = 0) →
    ∃ P : Law (ι → α), (∀ x, P.w x ≠ 0 → ∀ r r', ¬ G.Adj (r, x r) (r', x r')) ∧
      (∀ (S : Finset ι) (z : ι → α), 2 ≤ #S → P.E (fun x => ind (∀ r ∈ S, x r = z r))
        ≤ √2 ^ (#S - 1) / (2 * (d : ℝ)) ^ #S) ∧
      ∀ r a, |P.E (fun x => ind (x r = a)) - (1 + gam * h (r, a)) / (2 * d)|
        ≤ gam / 4 / (2 * d) := by
  have g0 : (0 : ℝ) < gam := by unfold gam; norm_num
  have g1 : gam ≤ 1 / 4 := by unfold gam; norm_num
  obtain ⟨t₀, ht₀⟩ := exists_large
  obtain ⟨D₁, D8, hproc⟩ := process (ω := 1 / 200000) (κ := 8 * gam) (by norm_num) (by norm_num)
    (by linarith) (by unfold gam; norm_num)
  set t₁ := max (max t₀ D₁) (10 ^ 7) with ht₁
  have a1 : t₀ ≤ t₁ := (le_max_left _ _).trans (le_max_left _ _)
  have a2 : D₁ ≤ t₁ := (le_max_right _ _).trans (le_max_left _ _)
  have a3 : 10 ^ 7 ≤ t₁ := le_max_right _ _
  have t1p : 0 < t₁ := by linarith
  have t13 : t₁ ≤ t₁ ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have t19 : 10 ^ 9 ≤ t₁ ^ 3 := by
    calc (10 : ℝ) ^ 9 ≤ (10 ^ 7) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) a3 3
  refine ⟨t₁ ^ 3, by linarith, ?_⟩
  intro ι α _ _ _ _ G hrow d J M hM hM2 hd hα hdeg hloc h h2 hsum
  have M9 : 10 ^ 9 ≤ M := t19.trans hM
  have M0 : 0 < M := by linarith
  set t := cr M with ht
  have tt : t₁ ≤ t := le_cr M0.le hM
  have t7 : 10 ^ 7 ≤ t := a3.trans tt
  have tp : 0 < t := by linarith
  have t3 : t ^ 3 = M := cr_pow M0.le
  have P1 : (1 : ℝ) ≤ 2 ^ (J + 1) := one_le_pow₀ one_le_two
  have d0 : (0 : ℝ) < d := by rw [hd]; positivity
  -- relative size of the deviations
  set τ := 4 / t with hτ
  have τ0 : 0 ≤ τ := by positivity
  have τ1 : τ ≤ 1 / 1000000 := by
    rw [hτ, div_le_div_iff₀ tp (by norm_num)]; linarith
  have eτ : 8 * t ^ 2 = 2 * M * τ := by rw [hτ, ← t3]; field_simp; norm_num
  have dev : 8 * t ^ 2 ≤ gam * M := by
    rw [eτ]; unfold gam; nlinarith
  obtain ⟨ν, n1, n2, n3⟩ := sublists (G := G) ht₀ g0.le g1 (a1.trans tt) (by linarith) hd hα hdeg
    hloc h h2 hsum
  set L₀ := 2 * M - 8 * t ^ 2 with hL₀
  set D := (1 + 3 * gam) * M with hD
  have MD : M ≤ D := by rw [hD]; nlinarith
  have hinv : ∀ Λ, ν.w Λ ≠ 0 → Inv G L₀ (3 * D) D (9 * cr D ^ 2) Λ := fun Λ hΛ => by
    have H := n1 Λ hΛ
    refine ⟨fun r => Or.inr ?_, fun r => ?_, fun u => ?_, fun u r => ?_⟩
    · have := (abs_le.1 (H.card r)).1; rw [hL₀]; linarith
    · have := (abs_le.1 (H.card r)).2; linarith
    · have := H.deg u; rw [hD]; linarith
    · have h3 := H.loc u r
      have h4 : 2 * (1 / (2 * t₁ ^ 3)) * M ≤ 2 := by
        have : 2 * (1 / (2 * t₁ ^ 3)) * M = M / t₁ ^ 3 := by field_simp
        rw [this, div_le_iff₀ (by positivity)]; exact hM2.le
      have h5 : t ^ 2 ≤ cr D ^ 2 := pow_le_pow_left₀ tp.le (cr_mono M0.le MD) 2
      nlinarith
  have D8' : D₁ ≤ D := by linarith
  have L1 : (2 - gam) * M ≤ L₀ := by rw [hL₀]; linarith
  have L00 : 0 < L₀ := by nlinarith
  obtain ⟨Q, hQ⟩ := ν.exists_kernel fun Λ hΛ => hproc D D8' G hrow L₀
    (by rw [hL₀, hD]; nlinarith) (by rw [hL₀]; nlinarith [sq_nonneg t]) Λ (hinv Λ hΛ)
  have low : ∀ Λ, ν.w Λ ≠ 0 → ∀ r, (Λ r).Nonempty := fun Λ hΛ r => by
    have := (abs_le.1 ((n1 Λ hΛ).card r)).1
    refine card_pos.1 ?_
    have : (0 : ℝ) < #(Λ r) := by linarith
    exact_mod_cast this
  -- probabilities of given labels
  set G₀ := (1 + 2 * (8 * gam)) * Real.log 2 + 1 / 200000 with hG₀
  have G00 : 0 ≤ G₀ := by
    have := Real.log_nonneg (one_le_two (α := ℝ)); positivity
  have hb : ∀ v, 0 ≤ 1 + gam * h v ∧ 1 + gam * h v ≤ 1 + 2 * gam := fun v => by
    have := abs_le.1 (h2 v); constructor <;> nlinarith [this.1, this.2]
  have he : Real.exp (2 / M) ≤ 1 + 4 / M := by
    have h3 : 2 / M ≤ 1 := by rw [div_le_one M0]; linarith
    have h5 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 2 / M)
      (by rw [abs_of_nonneg (by positivity)]; exact h3))).2
    have h6 : (2 / M) ^ 2 ≤ 2 / M := by
      rw [pow_two]; exact mul_le_of_le_one_left (by positivity) h3
    have h7 : 4 / M = 2 / M + 2 / M := by ring
    linarith
  have up : ∀ (S : Finset ι) (z : ι → α), S.Nonempty →
      (ν.bind Q).E (fun x => ind (∀ r ∈ S, x r = z r))
        ≤ (1 + 1 / 200000) ^ #S * G₀ ^ (#S - 1) / (L₀ * D ^ (#S - 1))
          * ∏ r ∈ S, (Real.exp (2 / M) * (M / d) * (1 + gam * h (r, z r))) := by
    intro S z hS
    rw [Law.bind_E]
    have K0 : 0 ≤ (1 + 1 / 200000 : ℝ) ^ #S * G₀ ^ (#S - 1) / (L₀ * D ^ (#S - 1)) := by
      have : 0 < D := by linarith
      positivity
    have h3 : ν.E (fun Λ => (Q Λ).E fun x => ind (∀ r ∈ S, x r = z r))
        ≤ ν.E fun Λ => (1 + 1 / 200000) ^ #S * G₀ ^ (#S - 1) / (L₀ * D ^ (#S - 1))
          * ind (∀ r ∈ S, z r ∈ Λ r) := by
      refine ν.E_mono_supp fun Λ hΛ => ?_
      by_cases hz : ∀ r ∈ S, z r ∈ Λ r
      · rw [ind_true hz, mul_one]; exact (hQ Λ hΛ).up S z hS hz
      · rw [ind_false hz, mul_zero]
        refine (Q Λ).E_le_of fun x hx => (ind_false fun h4 => hz fun r hr => ?_).le
        rw [← h4 r hr]; exact (hQ Λ hΛ).mem x hx r (low Λ hΛ r)
    rw [Law.E_smul] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (n2 S z) K0)
  refine ⟨ν.bind Q, fun x hx r r' hadj => ?_, fun S z hS => ?_, fun r a => ?_⟩
  · obtain ⟨Λ, hΛ, hx'⟩ := ν.bind_supp hx
    have H := hQ Λ hΛ
    exact H.legal x hx' r r' ⟨H.mem x hx' r (low Λ hΛ r), H.mem x hx' r' (low Λ hΛ r'), hadj⟩
  · refine (up S z (card_pos.1 (by omega))).trans ?_
    obtain ⟨n, hn⟩ : ∃ n, #S = n + 1 := ⟨#S - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel]
    have h3 : ∏ r ∈ S, (Real.exp (2 / M) * (M / d) * (1 + gam * h (r, z r)))
        ≤ (Real.exp (2 / M) * (1 + 2 * gam) * (M / d)) ^ (n + 1) := by
      rw [← hn, ← prod_const]
      refine prod_le_prod₀ (fun r _ => ?_) fun r _ => ?_
      · have := (hb (r, z r)).1; positivity
      · calc _ ≤ Real.exp (2 / M) * (M / d) * (1 + 2 * gam) :=
              mul_le_mul_of_nonneg_left (hb (r, z r)).2 (by positivity)
          _ = _ := by ring
    have Dp : 0 < D := by linarith
    set B := (1 + 1 / 200000) * (Real.exp (2 / M) * (1 + 2 * gam)) with hB
    have hB1 : B ≤ 1 + 3 * gam := by
      have i1 : 1 / M ≤ 1 / 10 ^ 9 := one_div_le_one_div_of_le (by norm_num) M9
      have h4 : Real.exp (2 / M) ≤ 1 + 1 / 1000000 := by
        have : 4 / M = 4 * (1 / M) := by ring
        rw [this] at he; linarith
      rw [hB]; unfold gam; linarith
    calc _ ≤ (1 + 1 / 200000) ^ (n + 1) * G₀ ^ n / (L₀ * D ^ n)
          * (Real.exp (2 / M) * (1 + 2 * gam) * (M / d)) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = G₀ ^ n / (L₀ * D ^ n) * (B * (M / d)) ^ (n + 1) := by
          have : B * (M / d) = (1 + 1 / 200000) * (Real.exp (2 / M) * (1 + 2 * gam) * (M / d)) := by
            rw [hB]; ring
          rw [this, mul_pow (1 + 1 / 200000 : ℝ)]; ring
      _ ≤ _ := many_num (by omega) M0 d0 MD L1 (by rw [hB]; positivity) hB1 G00
          (base_num rfl hG₀)
  · obtain ⟨k1, k2⟩ := one_num (L := L₀) (U := 2 * M + 8 * t ^ 2) (d := d)
      (c := 1 + gam * h (r, a)) (t := τ) M9 d0 (hb (r, a)).1
      ((hb (r, a)).2.trans (by unfold gam; norm_num)) τ0 τ1 (by rw [hL₀, eτ]; ring)
      (by rw [eτ]; ring) he
    rw [abs_le]
    constructor
    · -- lower bound
      have h3 : ν.E (fun Λ => (1 - 1 / 200000) / (2 * M + 8 * t ^ 2) * ind (a ∈ Λ r))
          ≤ (ν.bind Q).E (fun x => ind (x r = a)) := by
        rw [Law.bind_E]
        refine ν.E_mono_supp fun Λ hΛ => ?_
        by_cases ha : a ∈ Λ r
        · rw [ind_true ha, mul_one]
          refine le_trans ?_ ((hQ Λ hΛ).low r a ha)
          have h4 : (0 : ℝ) < #(Λ r) := by exact_mod_cast card_pos.2 ⟨a, ha⟩
          have h5 := (abs_le.1 ((n1 Λ hΛ).card r)).2
          exact div_le_div_of_nonneg_left (by norm_num) h4 (by linarith)
        · rw [ind_false ha, mul_zero]; exact (Q Λ).E_nonneg fun _ => ind_nonneg _
      rw [Law.E_smul] at h3
      have h4 := mul_le_mul_of_nonneg_left (n3 r a)
        (by positivity : 0 ≤ (1 - 1 / 200000) / (2 * M + 8 * t ^ 2))
      linarith
    · -- upper bound
      have h3 := up {r} (fun _ => a) (singleton_nonempty r)
      simp only [card_singleton, mem_singleton, forall_eq, Nat.sub_self, pow_zero, pow_one,
        mul_one, prod_singleton] at h3
      linarith

end
end Pointwise
