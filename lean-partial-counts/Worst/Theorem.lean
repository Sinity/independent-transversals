import Worst.Continuity
import Worst.Support

/-!
# The worst row in the positive-mass model

Theorem 1.5 of *The ring minimizes weighted sums*. The two formulae
include their common endpoint. The limit from the right exists at
the unique discontinuity and is strictly smaller than the left limit.
-/

open Filter Topology Set Neutral
namespace Worst
noncomputable section

private lemma refine_corner {X : ℝ} (hx : 1 < X) (hx2 : X < 2)
    (ex : Real.exp X = 2*X^2) :
    4.5373 < X^2/(X-1) ∧ X^2/(X-1) < 4.5374 := by
  have ha : 2*(1.48796:ℝ)^2 < Real.exp 1.48796 := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 14)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hb : Real.exp 1.4879625 < 2*(1.4879625:ℝ)^2 := by
    have e : Real.exp 1.4879625 = Real.exp 0.74398125 ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h := Real.exp_bound' (x := 0.74398125) (by norm_num) (by norm_num)
      (n := 12) (by norm_num)
    rw [e]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le h 2) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hp : 0 < X := by linarith
  have h1 : 1.48796 ≤ X := by
    by_contra! h
    have h' := ratio_anti hp h (by norm_num)
    rw [ex] at h'
    nlinarith [mul_lt_mul_of_pos_right ha (sq_pos_of_pos hp)]
  have h2 : X ≤ 1.4879625 := by
    by_contra! h
    have h' := ratio_anti (by norm_num) h hx2.le
    rw [ex] at h'
    nlinarith [mul_lt_mul_of_pos_right hb (sq_pos_of_pos hp)]
  rw [lt_div_iff₀ (sub_pos.mpr hx), div_lt_iff₀ (sub_pos.mpr hx)]
  constructor <;> nlinarith

/-- Unique discontinuity on positive activities, including the direction of
the jump, its two limits, and the bound on the entire upper interval. -/
theorem one_jump : ∃ X t₀ : ℝ, X ∈ Ioo (1:ℝ) 2 ∧ Real.exp X = 2*X^2 ∧
    (∀ Y ∈ Ioo (1:ℝ) 2, Real.exp Y = 2*Y^2 → Y = X) ∧
    t₀ = X^2/(X-1) ∧ 4.5373 < t₀ ∧ t₀ < 4.5374 ∧
    worstValue t₀ = 1/X ∧ 0.67 < 1/X ∧
    (∀ t, t₀ < t → worstValue t < 0.19) ∧
    Tendsto worstValue (𝓝[<] t₀) (𝓝 (1/X)) ∧
    (∃ v ≤ 0.19, Tendsto worstValue (𝓝[>] t₀) (𝓝 v)) ∧
    ∀ t, 0 < t → (ContinuousAt worstValue t ↔ t ≠ t₀) := by
  obtain ⟨X, t₀, hx, hx2, ex, et, h0, -, hglb, h67, h19⟩ := jump
  have h1 : 1 < X := by linarith
  have h2 : X < 2 := by linarith
  have ht : 0 < t₀ := by linarith
  have hdigits := refine_corner h1 h2 ex
  rw [← et] at hdigits
  have hv : worstValue t₀ = 1/X := hglb.sInf_eq
  have hu (t : ℝ) (h : t₀ < t) : worstValue t < 0.19 := by
    obtain ⟨v, hlt, hgl⟩ := h19 t h
    exact hgl.sInf_eq.trans_lt hlt
  have hlt : ∀ᶠ u in 𝓝[>] t₀, worstValue u ≤ 0.19 := by
    filter_upwards [self_mem_nhdsWithin] with u hu' using (hu u hu').le
  refine ⟨X, t₀, ⟨h1,h2⟩, ex, fun Y hy ey ↦
    corner_unique (by linarith [hy.1]) hy.2.le ey (by linarith) h2.le ex,
    et, hdigits.1, hdigits.2, hv, h67, hu, by rw [← hv]; exact value_left ht, ?_, ?_⟩
  · obtain ⟨x, hl, -, -⟩ := firstX_right ht
    have hh : ∀ᶠ u in 𝓝[>] t₀, 0 < u ∧ (¬ Below u ∨ Crossing u) := by
      obtain ⟨τ, -, hτ, -, -, h⟩ := crossing_exists
      filter_upwards [self_mem_nhdsWithin] with u hu'
      have htu : t₀ < u := hu'
      have hp := ht.trans htu
      exact ⟨hp, .inl (mt (h u hp).mp (by linarith))⟩
    exact ⟨_, le_of_tendsto (high_limit hl hh) hlt, high_limit hl hh⟩
  · intro t hp
    constructor
    · rintro hc rfl
      have hh := le_of_tendsto (hc.continuousWithinAt (s := Ioi t)).tendsto hlt
      linarith
    · intro hn
      rw [et] at hn
      exact continuousAt_iff_continuous_left'_right'.mpr
        ⟨value_left hp, value_right hp h1 h2 ex hn⟩

/-- The two branches of Theorem 1.5. At `τ` the choices of `b` agree.
The positive-mass probability set has no least element. See `one_jump`
for the discontinuity assertion. -/
theorem worst_row_all : ∃ τ : ℝ, 3.070868 < τ ∧ τ < 3.07087 ∧
    (∀ t, 0 < t → (t / √(1+4*t) = Real.log ((1+√(1+4*t))/2) ↔ t = τ)) ∧
    best τ = 1-frac τ ∧
    ∀ t, 0 < t →
      IsGLB (positiveValues t) (worstValue t) ∧
      (∀ p ∈ positiveValues t, worstValue t < p) ∧
      (t ≤ τ → frac t ∈ Ioo (0:ℝ) 1 ∧ t = frac t/(1-frac t)^2 ∧
        worstValue t = 2*(1-frac t)/(1/t+2*(1-frac t)) ∧ worstValue t = 1-1/√(1+4*t)) ∧
      (τ ≤ t → IsGreatest {b | b ∈ Ioo (0:ℝ) 1 ∧ b = Real.exp (-1/(1/t+2*b))} (best t) ∧
        worstValue t = 2*best t/(1/t+2*best t)) := by
  obtain ⟨τ, h1, h2, he, hu, h⟩ := crossing_exists
  refine ⟨τ, h1, h2, hu, endpoint (by linarith) he, fun t ht ↦ ?_⟩
  rw [positiveValues_eq ht]
  refine ⟨(omega_spec ht).1, (omega_spec ht).2, fun hl ↦ ?_, fun hh ↦ ?_⟩
  · have eq := omega_low ht ((h t ht).mpr hl)
    exact ⟨(frac_spec ht).1, (frac_spec ht).2.1, eq.trans (long_value ht).symm, eq⟩
  · refine ⟨best_open ht, omega_high ht ?_⟩
    rcases hh.eq_or_lt with e | e
    · exact .inr ((hu t ht).mpr e.symm)
    · exact .inl (mt (h t ht).mp e.not_ge)

end
end Worst
