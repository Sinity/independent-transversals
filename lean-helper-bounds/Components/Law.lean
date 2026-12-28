import Helpers.Main

/-!
# The least potential for every weight

For a nonempty closed family `F`, every nonnegative weight `Q` on words and every `t ≥ 0`, some
member `X` of `F` has `∑ τ, Q τ * (1 + d * t) ^ #{i | X i = τ i} ≤ (4.71 * (1 + t)) ^ n * ∑ τ, Q τ`.
-/

namespace Components

open Finset Function Filter
open Set (Icc Ico Ici Icc_subset_Ici_self)
open ConstantTen (Closed)
open Potential Helpers
open scoped Topology

noncomputable section

/-- The profile stays below `1 / (1 + t)`. -/
theorem g_le {t : ℝ} (ht : 0 < t) : Integral.g t ≤ 1 / (1 + t) := by
  rcases lt_or_ge t (299 / 5000) with c | c
  · rw [Integral.g_early c, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · obtain ⟨l, hl, e⟩ := Integral.g_level c
    rw [e]
    have h1 : 1 / (2 + t) ≤ 1 / (1 + t) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : 0 ≤ 1 - l / 2 := by linarith [hl.le_one]
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    rw [div_eq_mul_one_div (l / 2), div_eq_mul_one_div (1 - l / 2)]
    linarith

def a₀ : ℚ := 1 / (4 * Integral.startZ - 10)

theorem valid₀ : Integral.valid Integral.last a₀ Integral.pieces :=
  (Integral.cert_base Integral.cert_main).1

theorem a₀_pos : (0 : ℝ) < a₀ := by exact_mod_cast Integral.valid_pos valid₀

/-- The tail integral is at most that of `1 / (1 + t)`. -/
theorem G_le {z : ℝ} (hz : (a₀ : ℝ) ≤ z) : z * Real.exp (Integral.G z) ≤ 1 + z := by
  have z0 := a₀_pos.trans_le hz
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log t - Integral.G t
  have hd : ∀ t ≥ (a₀ : ℝ), HasDerivWithinAt f (1 / (1 + t) - 1 / t + Integral.g t / t) (Ici t) t := by
    intro t ht
    have t0 := a₀_pos.trans_le ht
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + t)) t :=
      ((hasDerivAt_id' t).const_add 1).log (by linarith)
    have h2 : HasDerivAt Real.log (1 / t) t := by simpa using Real.hasDerivAt_log t0.ne'
    have h3 : HasDerivWithinAt Integral.G (-Integral.g t / t) (Ici t) t :=
      Integral.tail_deriv valid₀ ht
    have h := (h1.sub h2).hasDerivWithinAt.sub h3
    convert h using 1
    ring
  have hc : ContinuousOn f (Ici (a₀ : ℝ)) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (Integral.tail_cont valid₀)
    · exact ContinuousOn.log (by fun_prop) fun t ht ↦ by
        have := a₀_pos.trans_le ht
        linarith
    · exact Real.continuousOn_log.mono fun t ht ↦ (a₀_pos.trans_le ht).ne'
  have step : ∀ T ≥ z, f T ≤ f z := fun T hT ↦
    image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ f z) (B' := fun _ ↦ 0)
      (hc.mono fun t ht ↦ hz.trans ht.1) (fun t ht ↦ hd t (hz.trans ht.1)) le_rfl
      continuousOn_const (fun t _ ↦ hasDerivWithinAt_const t _ _)
      (fun t ht ↦ by
        have t0 := z0.trans_le ht.1
        have h1 := div_le_div_of_nonneg_right (g_le t0) t0.le
        have h2 : 1 / (1 + t) - 1 / t + 1 / (1 + t) / t = 0 := by field_simp; ring
        linarith) ⟨hT, le_rfl⟩
  have lim : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.log (1 + t) - Real.log t) atTop (𝓝 0) := by
      simpa [add_comm] using Real.tendsto_log_comp_add_sub_log 1
    have h2 : Tendsto Integral.G atTop (𝓝 0) := Integral.tail_limit valid₀
    simpa only [f, sub_zero] using h1.sub h2
  have h0 : 0 ≤ f z := le_of_tendsto lim (eventually_atTop.2 ⟨z, step⟩)
  have h1 : Integral.G z ≤ Real.log ((1 + z) / z) := by
    rw [Real.log_div (by linarith) z0.ne']
    simp only [f] at h0
    linarith
  have h2 := (Real.exp_le_exp.2 h1).trans_eq (Real.exp_log (by positivity))
  calc z * Real.exp (Integral.G z) ≤ z * ((1 + z) / z) := mul_le_mul_of_nonneg_left h2 z0.le
    _ = 1 + z := by field_simp

/-- The integrating factor. -/
theorem factor_deriv {G : ℝ → ℝ} {v t : ℝ} (ht : 0 < t) (n : ℕ)
    (h : HasDerivWithinAt G (-v / t) (Ici t) t) :
    HasDerivWithinAt (fun t ↦ (Real.exp (-G t) / t) ^ n)
      ((Real.exp (-G t) / t) ^ n * n * (v - 1) / t) (Ici t) t := by
  have D := (h.neg.exp.fun_div (hasDerivAt_id' t).hasDerivWithinAt ht.ne').fun_pow n
  convert D using 1
  cases n with
  | zero => simp
  | succ k =>
    simp only [Pi.neg_apply, Nat.succ_sub_one, pow_succ]
    field_simp

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {G : SimpleGraph (ι × κ)} [DecidableRel G.Adj] {d : ℕ} {F : Finset (ι → κ)}
  {Q : (ι → κ) → ℝ}

/-- The potentials for a weight, as those of the integral with the words of `F` as states. The
targets range over all words, so we index states by words and restrict to `F` at the minimum. -/
theorem pot_deriv (S : Finset ι) (X : ι → κ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t ↦ pot Q (d * t) S X)
      ((#S * pot Q (d * t) S X - ∑ i ∈ S, pot Q (d * t) (S.erase i) X) / t) t := by
  have h := Balance.derivative Q (fun x y i ↦ if x i = y i then (d : ℝ) else 0) S X ht
  have e (S : Finset ι) (t : ℝ) :
      Balance.pot Q (fun x y i ↦ if x i = y i then (d : ℝ) else 0) S X t = pot Q (d * t) S X := by
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [agr]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    by_cases h : X i = τ i
    · simp only [h, if_true]
      ring
    · simp [h]
  simp only [e] at h
  convert h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (e S t).symm) using 5
  ext
  simp

/-- **The least potential for every weight.** -/
theorem least_potential (h : Closed G d F) (hF : F.Nonempty) (hQ : ∀ τ, 0 ≤ Q τ) {z : ℝ}
    (hz : 0 ≤ z) : ∃ X ∈ F,
      pot Q (d * z) univ X ≤ (4.71 * (1 + z)) ^ Fintype.card ι * ∑ τ, Q τ := by
  have hd := h.d_pos
  have hS : 0 ≤ ∑ τ, Q τ := sum_nonneg fun τ _ ↦ hQ τ
  have hZ : (d : ℝ) * a₀ * (meanZ / d) = Integral.startZ * a₀ := by
    rw [meanZ, Integral.startZ]
    push_cast
    field_simp
  rcases le_total z a₀ with c | c
  · obtain ⟨Y, hY, h1⟩ := start h hF hQ (by positivity : 0 ≤ d * z)
    refine ⟨Y, hY, h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ _) hS)⟩
    · unfold meanZ
      positivity
    · have e : (d : ℝ) * z * (meanZ / d) = meanZ * z := by field_simp
      rw [e]
      have : z ≤ 1 / 250 := c.trans (by norm_num [a₀, Integral.startZ])
      unfold meanZ
      norm_num
      linarith
  · obtain ⟨hv, hp, hD⟩ := Integral.cert_base Integral.cert_main
    have : Nonempty F := hF.to_subtype
    have z0 := a₀_pos.trans_le c
    set n := Fintype.card ι
    let H : ℝ → ℝ := fun t ↦ (Real.exp (-Integral.G t) / t) ^ n
    have Hp (t : ℝ) (ht : (a₀ : ℝ) ≤ t) : 0 < H t :=
      pow_pos (div_pos (Real.exp_pos _) (a₀_pos.trans_le ht)) _
    have Hc : ContinuousOn H (Ici (a₀ : ℝ)) :=
      ((Integral.tail_cont valid₀).neg.rexp.div continuousOn_id
        fun _ ht ↦ (a₀_pos.trans_le ht).ne').pow _
    have Hd (t : ℝ) (ht : (a₀ : ℝ) ≤ t) :
        HasDerivWithinAt H (H t * n * (Integral.g t - 1) / t) (Ici t) t :=
      factor_deriv (a₀_pos.trans_le ht) n (Integral.tail_deriv valid₀ ht)
    obtain ⟨Y, hY, h1⟩ := start h hF hQ (by have := a₀_pos; positivity : 0 ≤ d * (a₀ : ℝ))
    rw [hZ] at h1
    set K := H a₀ * (((1.01 : ℝ) ^ 18 * (1 + Integral.startZ * a₀)) ^ n * ∑ τ, Q τ)
    obtain ⟨X, hX⟩ := Balance.fence (X := F) (fun x t ↦ H t * pot Q (d * t) univ x.1) (K := K) c
      (fun x ↦ (Hc.mono Icc_subset_Ici_self).mul fun t ht ↦
        (pot_deriv univ x.1 (a₀_pos.trans_le ht.1)).continuousAt.continuousWithinAt)
      ⟨⟨Y, hY⟩, mul_le_mul_of_nonneg_left h1 (Hp _ le_rfl).le⟩ (by
        intro t ht
        have t0 := a₀_pos.trans_le ht.1
        obtain ⟨X, hX, hmin⟩ := exists_min_image F (pot Q (d * t) univ) hF
        have hh := Hp t ht.1
        refine ⟨⟨X, hX⟩, fun y ↦ mul_le_mul_of_nonneg_left (hmin y.1 y.2) hh.le, _, ?_,
          (Hd t ht.1).mul (pot_deriv univ X t0).hasDerivWithinAt⟩
        have hr : n * Integral.g t * pot Q (d * t) univ X ≤
            ∑ i, pot Q (d * t) (univ.erase i) X := by
          rcases (pot_nonneg (S := univ) (X := X) hQ (by positivity : 0 ≤ d * t)).eq_or_lt with
            e | h0
          · rw [← e, mul_zero]
            exact sum_nonneg fun i _ ↦ pot_nonneg hQ (by positivity)
          rcases lt_or_ge t (299 / 5000) with c | c
          · rw [Integral.g_early c]
            exact early_pot h hX hQ t0.le (by linarith) h0 hmin
          · exact rows_rule h hX hQ t0 (fun R H ↦ H.mean_profile c) h0 hmin
        have key := mul_le_mul_of_nonneg_left hr hh.le
        rw [card_univ]
        calc _ = (H t * (n * Integral.g t * pot Q (d * t) univ X) -
              H t * ∑ i, pot Q (d * t) (univ.erase i) X) / t := by ring
          _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) t0.le)
    refine ⟨X.1, X.2, ?_⟩
    have hb : Integral.base a₀ Integral.startZ Integral.startLoss Integral.pieces =
        Real.exp (-Integral.G a₀) / a₀ * ((1.01 : ℝ) ^ 18 * (1 + Integral.startZ * a₀)) := by
      rw [Integral.base, startLoss_exp]
      rfl
    have hb' : Integral.base a₀ Integral.startZ Integral.startLoss Integral.pieces ≤ 4.71 := by
      refine hD.le.trans (by norm_num)
    have e1 : K = Integral.base a₀ Integral.startZ Integral.startLoss Integral.pieces ^ n *
        ∑ τ, Q τ := by
      rw [hb, mul_pow (Real.exp _ / _)]
      simp only [K, H]
      ring
    have e2 : pot Q (d * z) univ X.1 = (z * Real.exp (Integral.G z)) ^ n *
        (H z * pot Q (d * z) univ X.1) := by
      simp only [H]
      rw [← mul_assoc, ← mul_pow, Real.exp_neg]
      field_simp
      simp
    rw [e2]
    calc _ ≤ (z * Real.exp (Integral.G z)) ^ n * K := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = (Integral.base a₀ Integral.startZ Integral.startLoss Integral.pieces *
            (z * Real.exp (Integral.G z))) ^ n * ∑ τ, Q τ := by rw [e1, mul_pow]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ _) hS
        · exact mul_nonneg (le_of_lt hp) (by positivity)
        · exact mul_le_mul hb' (G_le c) (by positivity) (by norm_num)

end

end Components
