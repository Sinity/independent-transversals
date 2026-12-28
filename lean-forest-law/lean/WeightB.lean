import HiddenA

/-!
# Local estimates for the weight `W(t) = 1 + 0.323 t + 0.064 t²`

`visible_B` and `hidden_B` are the inequalities for weights `w ≤ W(2l)` without a condition on the
mean. The one-variable polynomial inequalities are proved from their Bernstein coefficients.
-/

namespace Thick
open Finset
open scoped Classical
noncomputable section

/-- the weight function -/
def Wt (t : ℝ) : ℝ := 1 + 323 / 1000 * t + 64 / 1000 * t ^ 2

lemma Wt_mono {s t : ℝ} (s0 : 0 ≤ s) (h : s ≤ t) : Wt s ≤ Wt t := by
  unfold Wt; nlinarith

lemma Wt_mul {s t : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ t) (h : s + t ≤ 1) : Wt s * Wt t ≤ Wt (s + t) := by
  have h1 := mul_nonneg s0 t0
  have h2 : s * t ≤ 1 / 4 := by nlinarith [sq_nonneg (s - t)]
  have h3 : 0 ≤ s * t * (128 / 1000 - (323 / 1000) ^ 2 - 323 / 1000 * (64 / 1000) * (s + t)
      - (64 / 1000) ^ 2 * (s * t)) := mul_nonneg h1 (by nlinarith)
  unfold Wt; nlinarith

namespace ScalarB

lemma no_cut0 {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    0 ≤ 259 / 1000 * u - 39 / 100 * u ^ 2 - 32 / 125 * u ^ 3 := by
  have a : 0 ≤ u - 0 := by linarith
  have b : 0 ≤ 1 / 4 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 3),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 3) (pow_nonneg b 0)]

lemma no_cut_top {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 43 / 200) :
    0 ≤ 791 / 12500 + 371 / 25000 * u - 351 / 1250 * u ^ 2 - 576 / 3125 * u ^ 3 := by
  have a : 0 ≤ u - 0 := by linarith
  have b : 0 ≤ 43 / 200 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 3),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 3) (pow_nonneg b 0)]

lemma no_cut_mid {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    0 ≤ 2599 / 50000 + 1461 / 25000 * u - 3003 / 10000 * u ^ 2 - 616 / 3125 * u ^ 3 := by
  have a : 0 ≤ u - 0 := by linarith
  have b : 0 ≤ 1 / 4 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 3),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 3) (pow_nonneg b 0)]

lemma cut_h0_top {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 43 / 200) :
    0 ≤ 791 / 12500 - 593 / 6250 * u + 576 / 3125 * u ^ 2 := by
  have a : 0 ≤ u - 0 := by linarith
  have b : 0 ≤ 43 / 200 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 0)]

lemma cut_h0_mid {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    0 ≤ 2599 / 50000 + 1871 / 50000 * u + 616 / 3125 * u ^ 2 := by
  have a : 0 ≤ u - 0 := by linarith
  have b : 0 ≤ 1 / 4 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 0)]

lemma cut_h1_0 {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    0 ≤ 759 / 1000 * u - 2649 / 1000 * u ^ 2 + 1067 / 500 * u ^ 3 + 32 / 125 * u ^ 4 := by
  have a : 0 ≤ u - 0 := by linarith
  have b : 0 ≤ 1 / 4 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 4),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 3),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 3) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 4) (pow_nonneg b 0)]

lemma cut_h1_top {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 43 / 200) :
    0 ≤ 791 / 12500 - 2711 / 25000 * u - 29391 / 25000 * u ^ 2 + 9603 / 6250 * u ^ 3 + 576 / 3125 * u ^ 4 := by
  have a : 0 ≤ u - 0 := by linarith
  have b : 0 ≤ 43 / 200 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 4),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 3),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 3) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 4) (pow_nonneg b 0)]

lemma cut_h1_mid {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) :
    0 ≤ 2599 / 50000 + 2323 / 50000 * u - 71937 / 50000 * u ^ 2 + 82159 / 50000 * u ^ 3 + 616 / 3125 * u ^ 4 := by
  have a : 0 ≤ u - 0 := by linarith
  have b : 0 ≤ 1 / 4 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 4),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 3),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 3) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 4) (pow_nonneg b 0)]

lemma vert_mid {u : ℝ} (h0 : 43 / 200 ≤ u) (h1 : u ≤ 1 / 4) :
    0 ≤ 73 / 1000 + 13 / 125 * u + 39 / 200 * u ^ 2 + 16 / 125 * u ^ 3 := by
  have a : 0 ≤ u - 43 / 200 := by linarith
  have b : 0 ≤ 1 / 4 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 3),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 3) (pow_nonneg b 0)]

lemma at_mid {u : ℝ} (h0 : 43 / 200 ≤ u) (h1 : u ≤ 1 / 4) :
    0 ≤ -(3611 / 50000) + 2579 / 6250 * u - 3003 / 10000 * u ^ 2 - 616 / 3125 * u ^ 3 := by
  have a : 0 ≤ u - 43 / 200 := by linarith
  have b : 0 ≤ 1 / 4 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 3),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 3) (pow_nonneg b 0)]

lemma disc {u : ℝ} (h0 : 1 / 4 ≤ u) (h1 : u ≤ 47 / 100) :
    0 ≤ -(149769 / 1000000) + 119317 / 125000 * u - 732583 / 500000 * u ^ 2 + 18389 / 125000 * u ^ 3 + 329591 / 1000000 * u ^ 4 - 156 / 3125 * u ^ 5 - 256 / 15625 * u ^ 6 := by
  have a : 0 ≤ u - 1 / 4 := by linarith
  have b : 0 ≤ 47 / 100 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 6),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 5),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 4),
    mul_nonneg (pow_nonneg a 3) (pow_nonneg b 3),
    mul_nonneg (pow_nonneg a 4) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 5) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 6) (pow_nonneg b 0)]

lemma vert_end {u : ℝ} (h0 : 47 / 100 ≤ u) (h1 : u ≤ 1 / 2) :
    0 ≤ -(613 / 1000) + 359 / 250 * u - 39 / 200 * u ^ 2 - 16 / 125 * u ^ 3 := by
  have a : 0 ≤ u - 47 / 100 := by linarith
  have b : 0 ≤ 1 / 2 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 3),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 3) (pow_nonneg b 0)]

lemma at_end {u : ℝ} (h0 : 1 / 4 ≤ u) (h1 : u ≤ 1 / 2) :
    0 ≤ 113 / 1000 - 29 / 100 * u + 16 / 125 * u ^ 2 := by
  have a : 0 ≤ u - 1 / 4 := by linarith
  have b : 0 ≤ 1 / 2 - u := by linarith
  linarith [mul_nonneg (pow_nonneg a 0) (pow_nonneg b 2),
    mul_nonneg (pow_nonneg a 1) (pow_nonneg b 1),
    mul_nonneg (pow_nonneg a 2) (pow_nonneg b 0)]

/-- linear interpolation -/
lemma interp {c c₁ p q : ℝ} (c0 : 0 ≤ c) (hc : c ≤ c₁) (h₁ : 0 < c₁) (hp : 0 ≤ p)
    (hq : 0 ≤ p + c₁ * q) : 0 ≤ p + c * q := by
  have h : 0 ≤ c₁ * (p + c * q) := by
    have := add_nonneg (mul_nonneg (sub_nonneg.2 hc) hp) (mul_nonneg c0 hq)
    linarith
  exact (mul_nonneg_iff_of_pos_left h₁).1 h

/-- small `u`: the bound with `h` -/
lemma one {u c h E X σ c₁ g : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1 / 4) (c0 : 0 ≤ c) (hc : c ≤ c₁)
    (h₁ : 0 < c₁) (c2 : c₁ ≤ 1) (h0 : 0 ≤ h) (hh : h * (1 - u) ≤ 2 * u) (hE : E ≤ c + h / 2)
    (hσ : σ * (4 * (1 - u)) = (1 - 2 * u) ^ 2) (hg : g = 323 / 500 * u + 32 / 125 * u ^ 2)
    (p1 : 0 ≤ (1 - u) * g - 387 / 1000 * u)
    (p2 : 0 ≤ (1 - u) * (c₁ / 2 + (1 - c₁ / 2) * g - 387 / 1000 * c₁) - 387 / 1000 * u)
    (p3 : 0 ≤ g + c₁ * (113 / 1000 - u - g / 2))
    (p4 : 0 ≤ (1 - u) ^ 2 * g + u * (1 - 2 * u) ^ 2 / 2 - 387 / 1000 * (u * (1 - u)))
    (p5 : 0 ≤ (1 - u) ^ 2 * (g + c₁ * (113 / 1000 - u - g / 2)) + u * (1 - 2 * u) ^ 2 / 2
      - 387 / 1000 * (u * (1 - u)))
    (X1 : X ≤ 1 - c + max (u * c - h * σ) 0) :
    387 / 1000 * E + X ≤ (1 - c / 2) * (1 + g) := by
  have s0 : 0 < 1 - u := by linarith
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have H0 : 0 ≤ h * (1 - u) := mul_nonneg h0 s0.le
  rcases le_total (u * c - h * σ) 0 with hcut | hcut
  · rw [max_eq_right hcut] at X1
    have q := interp c0 hc h₁ p1 (q := (1 - u) * (113 / 1000 - g / 2)) (by linarith)
    have r : 0 ≤ (c / 2 + (1 - c / 2) * g - 387 / 1000 * (c + h / 2)) * (1 - u) := by linarith
    have r' := (mul_nonneg_iff_of_pos_right s0).1 r
    linarith
  · rw [max_eq_left hcut] at X1
    have q3 : 0 ≤ g + c * (113 / 1000 - u - g / 2) := interp c0 hc h₁ g0 p3
    have q5 := interp c0 hc h₁ p4 (q := (1 - u) ^ 2 * (113 / 1000 - u - g / 2)) (by linarith)
    have r : 0 ≤ g + c * (113 / 1000 - u - g / 2) + h * (σ - 387 / 2000) := by
      rcases u0.eq_or_lt with hu | hu
      · have : h = 0 := by
          rw [← hu] at hh H0; linarith
        rw [this]; linarith
      · have r1 := add_nonneg (mul_nonneg (sub_nonneg.2 hh) (mul_nonneg (sq_nonneg (1 - u)) q3))
          (mul_nonneg H0 q5)
        have r2 : (2 * u - h * (1 - u)) * ((1 - u) ^ 2 * (g + c * (113 / 1000 - u - g / 2)))
            + h * (1 - u) * ((1 - u) ^ 2 * g + u * (1 - 2 * u) ^ 2 / 2 - 387 / 1000 * (u * (1 - u))
              + c * ((1 - u) ^ 2 * (113 / 1000 - u - g / 2)))
            = (g + c * (113 / 1000 - u - g / 2) + h * (σ - 387 / 2000))
              * (2 * u * (1 - u) ^ 2) := by
          rw [← hσ]; ring
        rw [r2] at r1
        exact (mul_nonneg_iff_of_pos_right (by positivity)).1 r1
    linarith

/-- The scalar inequality for a hidden parent. -/
lemma main {u c h E X σ : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1 / 2) (c0 : 0 ≤ c) (c1 : c ≤ 14 / 25)
    (h0 : 0 ≤ h) (hh : h * (1 - u) ≤ 2 * u) (E0 : 0 ≤ E) (E1 : E ≤ 1) (hE : E ≤ c + h / 2)
    (hσ : σ * (4 * (1 - u)) = (1 - 2 * u) ^ 2) (X1 : X ≤ 1 - c + max (u * c - h * σ) 0)
    (X2 : X ≤ 1 - c * (1 + E) / 2) :
    387 / 1000 * E + X ≤ (1 - c / 2) * Wt (2 * u) := by
  have s0 : 0 < 1 - u := by linarith
  set g := 323 / 500 * u + 32 / 125 * u ^ 2 with hg
  have eW : Wt (2 * u) = 1 + g := by rw [hg]; unfold Wt; ring
  rw [eW]
  by_cases h1 : u ≤ 43 / 200
  · refine one u0 (by linarith) c0 c1 (by norm_num) (by norm_num) h0 hh hE hσ hg ?_ ?_ ?_ ?_ ?_ X1
    · have := no_cut0 u0 (by linarith); rw [hg]; linarith
    · have := no_cut_top u0 h1; rw [hg]; linarith
    · have := cut_h0_top u0 h1; rw [hg]; linarith
    · have := cut_h1_0 u0 (by linarith); rw [hg]; linarith
    · have := cut_h1_top u0 h1; rw [hg]; linarith
  push Not at h1
  by_cases h2 : u ≤ 1 / 4 ∧ c ≤ 23 / 50
  · obtain ⟨h2, h3⟩ := h2
    refine one u0 h2 c0 h3 (by norm_num) (by norm_num) h0 hh hE hσ hg ?_ ?_ ?_ ?_ ?_ X1
    · have := no_cut0 u0 h2; rw [hg]; linarith
    · have := no_cut_mid u0 h2; rw [hg]; linarith
    · have := cut_h0_mid u0 h2; rw [hg]; linarith
    · have := cut_h1_0 u0 h2; rw [hg]; linarith
    · have := cut_h1_mid u0 h2; rw [hg]; linarith
  -- second bound: it is enough that `(1-c/2) g - (γ-c/2) E ≥ 0`
  suffices hs : 0 ≤ (1 - c / 2) * g - (387 / 1000 - c / 2) * E by linarith
  have gc : 0 ≤ 387 / 1000 - c / 2 := by linarith
  have g1 : g ≤ 1 := by rw [hg]; nlinarith
  -- `V` is the vertex of the parabola times `1-u`
  set V := (1 - u) * g / 2 + 387 / 1000 * (1 - u) - u / 2 with hV
  have par : 0 ≤ (1 - u) * g - 387 / 1000 * u - c * V + (1 - u) * c ^ 2 / 2 →
      0 ≤ (1 - c / 2) * g - (387 / 1000 - c / 2) * E := by
    intro hp
    have k1 := mul_le_mul_of_nonneg_left hE gc
    have k2 := mul_le_mul_of_nonneg_left hh gc
    have k3 : 0 ≤ ((1 - c / 2) * g - (387 / 1000 - c / 2) * E) * (1 - u) := by
      have k4 := mul_le_mul_of_nonneg_right k1 s0.le
      rw [hV] at hp
      linarith
    exact (mul_nonneg_iff_of_pos_right s0).1 k3
  by_cases h3 : u ≤ 1 / 4
  · have h4 : 23 / 50 < c := by
      by_contra h5; push Not at h5; exact h2 ⟨h3, h5⟩
    apply par
    have a1 := vert_mid h1.le h3
    have a2 := at_mid h1.le h3
    have a3 : 0 ≤ (c - 23 / 50) * ((1 - u) * (c + 23 / 50) / 2 - V) := by
      refine mul_nonneg (by linarith) ?_
      have := mul_pos s0 (sub_pos.2 h4)
      rw [hV, hg]; linarith
    have a4 : (1 - u) * g - 387 / 1000 * u - 23 / 50 * V + (1 - u) * (23 / 50) ^ 2 / 2 ≥ 0 := by
      rw [hV, hg]; linarith
    linarith
  push Not at h3
  by_cases h4 : u ≤ 47 / 100
  · apply par
    have a1 := disc h3.le h4
    have a2 : 0 ≤ ((1 - u) * g - 387 / 1000 * u - c * V + (1 - u) * c ^ 2 / 2)
        * (2 * (1 - u)) := by
      have a3 := sq_nonneg ((1 - u) * c - V)
      have a4 : 0 ≤ 2 * (1 - u) * ((1 - u) * g - 387 / 1000 * u) - V ^ 2 := by
        rw [hV, hg]; linarith
      linarith
    exact (mul_nonneg_iff_of_pos_right (by linarith)).1 a2
  push Not at h4
  have a1 := vert_end h4.le u1
  have a2 := at_end h3.le u1
  rcases le_total (1 - 2 * u) (c * (1 - u)) with h5 | h5
  · have b1 : (387 / 1000 - c / 2) * E ≤ 387 / 1000 - c / 2 := mul_le_of_le_one_right gc E1
    have b2 : 0 ≤ (g - 387 / 1000 + c * (1 - g) / 2) * (1 - u) := by
      have b3 := mul_le_mul_of_nonneg_right h5 (sub_nonneg.2 g1)
      have b4 : 0 ≤ (1 - u) * (g - 387 / 1000) + (1 - 2 * u) * (1 - g) / 2 := by
        rw [hg]; linarith
      linarith
    have b5 := (mul_nonneg_iff_of_pos_right s0).1 b2
    linarith
  · apply par
    -- the parabola decreases up to `c* = (1-2u)/(1-u)`
    have b4 : 0 ≤ (1 - u) * (g - 387 / 1000) + (1 - 2 * u) * (1 - g) / 2 := by
      rw [hg]; linarith
    have b6 : 1 - 2 * u ≤ V := by rw [hV, hg]; linarith
    have b7 : 0 ≤ (1 - 2 * u - c * (1 - u)) * (V - (c * (1 - u) + (1 - 2 * u)) / 2) :=
      mul_nonneg (by linarith) (by linarith)
    have b8 : ((1 - u) * g - 387 / 1000 * u - c * V + (1 - u) * c ^ 2 / 2) * (1 - u)
        = (1 - 2 * u - c * (1 - u)) * (V - (c * (1 - u) + (1 - 2 * u)) / 2)
          + (1 - u) * ((1 - u) * (g - 387 / 1000) + (1 - 2 * u) * (1 - g) / 2) := by
      rw [hV]; ring
    have b9 : 0 ≤ ((1 - u) * g - 387 / 1000 * u - c * V + (1 - u) * c ^ 2 / 2) * (1 - u) := by
      rw [b8]; exact add_nonneg b7 (mul_nonneg s0.le b4)
    exact (mul_nonneg_iff_of_pos_right s0).1 b9

/-- `(a+z)² W(1-z/2)` lies below its secant in `z`. -/
lemma secant {a z : ℝ} (a0 : 0 ≤ a) (a2 : a ≤ 2) (z0 : 0 ≤ z) (z2 : z ≤ 2) :
    (a + z) ^ 2 * Wt (1 - z / 2) ≤ 1387 / 1000 * a ^ 2 + z * (2 * a + 2 - 387 / 2000 * a ^ 2) := by
  have e : 1387 / 1000 * a ^ 2 + z * (2 * a + 2 - 387 / 2000 * a ^ 2)
      - (a + z) ^ 2 * Wt (1 - z / 2)
      = z / 2 * (1 - z / 2) * (4 - 4 * (387 / 1000) * (a + z / 2) + 64 / 1000 * (a + z) ^ 2) := by
    unfold Wt; ring
  have h : 0 ≤ 4 - 4 * (387 / 1000) * (a + z / 2) + 64 / 1000 * (a + z) ^ 2 := by
    have e' : 4 - 4 * (387 / 1000) * (a + z / 2) + 64 / 1000 * (a + z) ^ 2
        = 380 / 1000 + (2 - a) * (1036 / 1000) + (1 - z / 2) * (524 / 1000)
          + 64 / 1000 * ((2 - a) + (2 - z)) ^ 2 := by ring
    rw [e']
    have := sq_nonneg ((2 - a) + (2 - z))
    linarith
  have := mul_nonneg (mul_nonneg (show 0 ≤ z / 2 by linarith) (show 0 ≤ 1 - z / 2 by linarith)) h
  linarith

/-- The scalar inequality for a visible parent. -/
lemma visible {a u : ℝ} (a0 : 0 ≤ a) (u0 : 0 ≤ u) (u1 : u ≤ 1 / 2) (h : a * (1 - u) ≤ 1) :
    1387 / 1000 * a ^ 2 * (1 - u) + (2 * a + 2 - 387 / 2000 * a ^ 2) * (1 - a * (1 - u))
      ≤ 2 * Wt (2 * u) := by
  have s0 : 0 < 1 - u := by linarith
  set p := a * (1 - u) with hp
  have p0 : 0 ≤ p := mul_nonneg a0 s0.le
  rcases le_total u (9 / 20) with h1 | h1
  · have k1 : 0 ≤ a ^ 2 * (1 - p) := mul_nonneg (sq_nonneg a) (by linarith)
    have k2 : 2 * u * a - 613 / 1000 * (1 - u) * a ^ 2 ≤ 4 * (323 / 1000) * u
        + 8 * (64 / 1000) * u ^ 2 := by
      have k3 : 0 ≤ 613 / 1000 * (1 - u) * (4 * (323 / 1000) + 8 * (64 / 1000) * u) - u := by
        nlinarith [mul_nonneg u0 (sub_nonneg.2 h1)]
      have k4 : 0 ≤ (4 * (323 / 1000) * u + 8 * (64 / 1000) * u ^ 2
          - (2 * u * a - 613 / 1000 * (1 - u) * a ^ 2)) * (613 / 1000 * (1 - u)) := by
        have k5 := sq_nonneg (613 / 1000 * (1 - u) * a - u)
        have k6 := mul_nonneg u0 k3
        linarith
      linarith [(mul_nonneg_iff_of_pos_right (by linarith)).1 k4]
    unfold Wt
    rw [hp] at k1 ⊢
    linarith
  · -- the left side is largest at `a (1-u) = 1`
    have k1 : 1387 / 1000 ≤ 2 * Wt (2 * u) * (1 - u) := by
      have e : 2 * Wt (2 * u) * (1 - u) - 1387 / 1000
          = (1 - 2 * u) * (1 - 323 / 1000 * (1 - 2 * u)
            - 64 / 1000 * (1 + (1 - 2 * u) - (1 - 2 * u) ^ 2)) := by unfold Wt; ring
      have : 0 ≤ (1 - 2 * u) * (1 - 323 / 1000 * (1 - 2 * u)
            - 64 / 1000 * (1 + (1 - 2 * u) - (1 - 2 * u) ^ 2)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    have k2 : 0 ≤ (1 - u) * (2 * u - 613 / 1000) - 613 / 1000 * (1 - u) * p
        + 387 / 2000 * p ^ 2 := by
      have k3 : 0 ≤ 2 * (387 / 1000) * (2 * u - 613 / 1000) - (613 / 1000) ^ 2 * (1 - u) := by
        linarith
      have k4 := sq_nonneg (387 / 1000 * p - 613 / 1000 * (1 - u))
      have k5 := mul_nonneg s0.le k3
      linarith
    have k6 := mul_nonneg (sub_nonneg.2 h) k2
    have k7 : (1387 / 1000 * a ^ 2 * (1 - u)
        + (2 * a + 2 - 387 / 2000 * a ^ 2) * (1 - a * (1 - u))) * (1 - u) ^ 2
        = 1387 / 1000 * (1 - u) - (1 - p) * ((1 - u) * (2 * u - 613 / 1000)
          - 613 / 1000 * (1 - u) * p + 387 / 2000 * p ^ 2) := by rw [hp]; ring
    have k8 : (1387 / 1000 * a ^ 2 * (1 - u)
        + (2 * a + 2 - 387 / 2000 * a ^ 2) * (1 - a * (1 - u))) * (1 - u) ^ 2
        ≤ 2 * Wt (2 * u) * (1 - u) ^ 2 := by
      rw [k7]
      have := mul_le_mul_of_nonneg_right k1 s0.le
      linarith
    exact le_of_mul_le_mul_right k8 (by positivity)

end ScalarB

namespace Link
variable {X Y : Type*} [Fintype X] [Fintype Y] {L : Link X Y}

namespace Pot
variable (P : L.Pot)

/-- **Visible parent**, second class of weights. -/
lemma visible_B {Z : Y → ℝ} (Z1 : ∀ y, Z y ≤ Wt (1 - 2 * L.v y)) (x : X) :
    (∑ y, L.β y * (P.f x y ^ 2 * Z y)) / 2 ≤ Wt (2 * L.u x) := by
  have hu := L.u_le x
  have s : ∑ y, L.β y * (P.f x y ^ 2 * Z y)
      ≤ 1387 / 1000 * (P.h x + P.c) ^ 2 * (1 - L.u x)
        + (2 * (P.h x + P.c) + 2 - 387 / 2000 * (P.h x + P.c) ^ 2)
          * (1 - (P.h x + P.c) * (1 - L.u x)) := by
    rw [← P.sumCz x, ← L.sumC x, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases hC : L.C x y
    · have : L.B x y = 1 := ite_eq_left hC
      rw [P.f_conflict hC, this]; simp
    · have : L.B x y = 0 := ite_eq_right hC
      rw [P.f_free hC, this]
      have hz := P.z_le4 y
      have hv := L.v_le y
      have h0 : Z y ≤ Wt (1 - P.z y / 2) :=
        (Z1 y).trans (Wt_mono (by linarith) (by linarith))
      have h1 := (mul_le_mul_of_nonneg_left h0 (sq_nonneg (P.h x + P.c + P.z y))).trans
        (ScalarB.secant (add_nonneg (P.h0 x) P.c0) (P.a_le x) (P.z0 y) (by linarith))
      have h2 := mul_le_mul_of_nonneg_left h1 (L.β0 y)
      calc _ = L.β y * ((P.h x + P.c + P.z y) ^ 2 * Z y) := by ring
        _ ≤ _ := h2
        _ = _ := by ring
  have t := ScalarB.visible (add_nonneg (P.h0 x) P.c0) (L.u0 x) hu (P.as_le x)
  linarith

/-! ### Hidden parent -/

/-- mass that the coupling puts on the labels in conflict with `x`, given `x'` -/
def pr (x x' : X) : ℝ := ∑ y, L.β y * (L.B x y * P.f x' y)

lemma pr0 (x x' : X) : 0 ≤ P.pr x x' :=
  sum_nonneg fun y _ => mul_nonneg (L.β0 y) (mul_nonneg (L.B0 x y) (P.f0 x' y))

lemma pr_mean (x : X) : ∑ x', L.α x' * P.pr x x' = L.u x := by
  simp only [pr, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have e : ∀ x', L.α x' * (L.β y * (L.B x y * P.f x' y))
      = L.β y * L.B x y * (L.α x' * P.f x' y) := fun x' => by ring
  simp only [e, ← mul_sum, P.col, mul_one]

lemma pr_compl (x x' : X) :
    ∑ y, L.β y * ((1 - L.B x y) * P.f x' y) = 1 - P.pr x x' := by
  have e : ∀ y, L.β y * ((1 - L.B x y) * P.f x' y)
      = L.β y * P.f x' y - L.β y * (L.B x y * P.f x' y) := fun y => by ring
  simp only [e, sum_sub_distrib, P.row]; rfl

/-- `1 - pr ≥ (1 - uD)(1 - 2u)` with `D = 2 - c`. -/
lemma pr_le (x x' : X) :
    (1 - L.u x * (2 - P.c)) * (1 - 2 * L.u x) ≤ 1 - P.pr x x' := by
  set b := ∑ y, L.β y * (L.B x y * (1 - L.B x' y)) with hb
  set m := 1 - L.u x' with hm
  have hu := L.u_le x
  have hu0 := L.u0 x
  have hu' := L.u_le x'
  have hc := P.c0
  have hc1 := P.c1
  have b0 : 0 ≤ b := sum_nonneg fun y _ => mul_nonneg (L.β0 y)
    (mul_nonneg (L.B0 x y) (by linarith [L.B1 x' y]))
  have bu : b ≤ L.u x := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (by nlinarith [mul_nonneg (L.B0 x y) (L.B0 x' y)]) (L.β0 y)
  have a0 : 0 ≤ P.h x' + P.c := add_nonneg (P.h0 x') hc
  -- `f x' y ≥ a'` off the conflicts of `x'`
  have i1 : (P.h x' + P.c) * (m - b) ≤ 1 - P.pr x x' := by
    rw [← P.pr_compl, hm, ← L.sumC x', hb, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have k1 : 0 ≤ L.β y * ((1 - L.B x y) * ((1 - L.B x' y) * P.z y)) :=
      mul_nonneg (L.β0 y) (mul_nonneg (by linarith [L.B1 x y])
        (mul_nonneg (by linarith [L.B1 x' y]) (P.z0 y)))
    unfold f
    linarith
  -- `f x' y ≤ a' + D`
  have i2 : P.pr x x' ≤ (P.h x' + P.c + (2 - P.c)) * b := by
    rw [hb, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have k0 : P.z y ≤ 2 - P.c := by
      have := P.z_le y
      have := mul_nonneg (show 0 ≤ 2 - P.c by linarith) (sub_nonneg.2 (L.v_le y))
      linarith
    have k1 : 0 ≤ L.β y * (L.B x y * ((1 - L.B x' y) * (2 - P.c - P.z y))) :=
      mul_nonneg (L.β0 y) (mul_nonneg (L.B0 x y)
        (mul_nonneg (by linarith [L.B1 x' y]) (by linarith)))
    unfold f
    linarith
  have m0 : 1 / 2 ≤ m := by rw [hm]; linarith
  have bm : 0 ≤ m - b := by linarith
  have j1 : (m - b) * (1 - (2 - P.c) * b) ≤ m * (1 - P.pr x x') := by
    have := mul_le_mul_of_nonneg_left i1 b0
    have := mul_le_mul_of_nonneg_left i2 bm
    linarith
  have j2 : m * (1 - 2 * L.u x) ≤ m - b := by
    have := mul_nonneg hu0 (sub_nonneg.2 m0)
    linarith
  have j3 : 1 - L.u x * (2 - P.c) ≤ 1 - (2 - P.c) * b := by
    have := mul_nonneg (show 0 ≤ 2 - P.c by linarith) (sub_nonneg.2 bu)
    linarith
  have j4 : 0 ≤ 1 - L.u x * (2 - P.c) := by
    have := mul_nonneg hu0 hc
    linarith
  have j5 := mul_le_mul j2 j3 j4 bm
  have j6 : m * ((1 - L.u x * (2 - P.c)) * (1 - 2 * L.u x)) ≤ m * (1 - P.pr x x') := by linarith
  exact le_of_mul_le_mul_left j6 (by linarith)

/-- First bound for the excess of the plain kernel. -/
lemma excess_one (x : X) {σ : ℝ} (σ0 : 0 ≤ σ)
    (hσ : σ * (4 * (1 - L.u x)) = (1 - 2 * L.u x) ^ 2) :
    P.excess (fun _ => 1) x ≤ 1 - P.c + max (L.u x * P.c - P.h x * σ) 0 := by
  have hu := L.u_le x
  have hu0 := L.u0 x
  have hh := P.h0 x
  have hc := P.c0
  have s0 : 0 < 1 - L.u x := by linarith
  have mz1 : P.mz (fun _ => 1) x = 1 := by
    simp only [mz, mul_one]; exact P.row x
  -- the kernel is at least `a (1 - pr)`
  have k1 : ∀ x', (P.h x + P.c) * (1 - P.pr x x') ≤ P.K (fun _ => 1) x x' := by
    intro x'
    rw [← P.pr_compl, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have := mul_nonneg (L.β0 y) (mul_nonneg (mul_nonneg (show 0 ≤ 1 - L.B x y by
      linarith [L.B1 x y]) (P.z0 y)) (P.f0 x' y))
    have e : P.f x y = (1 - L.B x y) * (P.h x + P.z y + P.c) := rfl
    rw [e]; linarith
  -- `σ pr ≤ u (1 - pr)`
  have k2 : ∀ x', P.pr x x' * σ ≤ (1 - P.pr x x') * L.u x := by
    intro x'
    have p1 := P.pr_le x x'
    set τ := (1 - L.u x * (2 - P.c)) * (1 - 2 * L.u x) with hτ
    have t1 : (1 - τ) * σ ≤ τ * L.u x := by
      have e : (τ * L.u x - (1 - τ) * σ) * (4 * (1 - L.u x))
          = L.u x * (1 - 2 * L.u x) * P.c := by
        have : (τ * L.u x - (1 - τ) * σ) * (4 * (1 - L.u x))
            = 4 * (1 - L.u x) * (τ * L.u x) - (1 - τ) * (σ * (4 * (1 - L.u x))) := by ring
        rw [this, hσ, hτ]; ring
      have : 0 ≤ (τ * L.u x - (1 - τ) * σ) * (4 * (1 - L.u x)) := by
        rw [e]; exact mul_nonneg (mul_nonneg hu0 (by linarith)) hc
      linarith [(mul_nonneg_iff_of_pos_right (by linarith)).1 this]
    have t2 := mul_nonneg σ0 (show 0 ≤ 1 - τ - P.pr x x' by linarith)
    have t3 := mul_nonneg hu0 (show 0 ≤ 1 - P.pr x x' - τ by linarith)
    linarith
  set ρ := max (L.u x * P.c - P.h x * σ) 0 with hρ
  have ρ0 : 0 ≤ ρ := le_max_right _ _
  -- pointwise bound for the negative part
  have k3 : ∀ x', L.u x * max (P.K (fun _ => 1) x x' - P.c) 0
      ≤ L.u x * (P.K (fun _ => 1) x x' - P.c) + P.pr x x' * ρ := by
    intro x'
    have p0 := P.pr0 x x'
    have q1 : L.u x * P.c - P.h x * σ ≤ ρ := le_max_left _ _
    rcases le_total 0 (P.K (fun _ => 1) x x' - P.c) with h | h
    · rw [max_eq_left h]
      linarith [mul_nonneg p0 ρ0]
    · rw [max_eq_right h, mul_zero]
      have r1 := mul_le_mul_of_nonneg_left (k1 x') hu0
      have r2 := mul_le_mul_of_nonneg_left (k2 x') hh
      have r3 := mul_le_mul_of_nonneg_left q1 p0
      linarith
  have k4 : L.u x * P.excess (fun _ => 1) x ≤ L.u x * (1 - P.c) + L.u x * ρ := by
    have h1 := sum_le_sum fun x' (_ : x' ∈ univ) => mul_le_mul_of_nonneg_left (k3 x') (L.α0 x')
    have e1 : ∑ x', L.α x' * (L.u x * max (P.K (fun _ => 1) x x' - P.c) 0)
        = L.u x * P.excess (fun _ => 1) x := by
      unfold excess; rw [mul_sum]; exact sum_congr rfl fun x' _ => by ring
    have e2 : ∑ x', L.α x' * (L.u x * (P.K (fun _ => 1) x x' - P.c) + P.pr x x' * ρ)
        = L.u x * (1 - P.c) + L.u x * ρ := by
      have e : ∀ x', L.α x' * (L.u x * (P.K (fun _ => 1) x x' - P.c) + P.pr x x' * ρ)
          = L.u x * (L.α x' * P.K (fun _ => 1) x x') - L.u x * P.c * L.α x'
            + ρ * (L.α x' * P.pr x x') := fun x' => by ring
      simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, P.K_mean, mz1, L.α1, P.pr_mean]
      ring
    rw [e1, e2] at h1
    exact h1
  rcases hu0.eq_or_lt with h | h
  · -- no conflicts at `x`: the kernel is at least `c`
    have pz : ∀ x', L.α x' * P.pr x x' = 0 := by
      have h1 := P.pr_mean x
      rw [← h] at h1
      have h2 := (sum_eq_zero_iff_of_nonneg fun x' _ =>
        mul_nonneg (L.α0 x') (P.pr0 x x')).1 h1
      exact fun x' => h2 x' (mem_univ x')
    have h3 : P.excess (fun _ => 1) x ≤ ∑ x', L.α x' * (P.K (fun _ => 1) x x' - P.c) := by
      refine sum_le_sum fun x' _ => ?_
      have r1 := mul_le_mul_of_nonneg_left (k1 x') (L.α0 x')
      have r2 : L.α x' * ((P.h x + P.c) * (1 - P.pr x x')) = L.α x' * (P.h x + P.c) := by
        linear_combination -(P.h x + P.c) * pz x'
      rw [r2] at r1
      have r3 := mul_nonneg (L.α0 x') hh
      rcases le_total 0 (P.K (fun _ => 1) x x' - P.c) with h' | h'
      · rw [max_eq_left h']
      · rw [max_eq_right h']; linarith
    have e3 : ∑ x', L.α x' * (P.K (fun _ => 1) x x' - P.c) = 1 - P.c := by
      simp only [mul_sub, sum_sub_distrib, P.K_mean, mz1, ← sum_mul, L.α1]; ring
    linarith
  · have : L.u x * P.excess (fun _ => 1) x ≤ L.u x * (1 - P.c + ρ) := by linarith
    exact le_of_mul_le_mul_left this h

/-- the largest admissible weight of a leaf -/
def Zmax (L : Link X Y) (y : Y) : ℝ := Wt (1 - 2 * L.v y)

omit P in
lemma one_le_Zmax (y : Y) : 1 ≤ Zmax L y := by
  have := L.v_le y
  have := sq_nonneg (1 - 2 * L.v y)
  unfold Zmax Wt; linarith

omit P in
lemma Zmax_le (y : Y) : Zmax L y - 1 ≤ 387 / 1000 * (1 - 2 * L.v y) := by
  have := mul_nonneg (show 0 ≤ 1 - 2 * L.v y by linarith [L.v_le y]) (L.v0 y)
  unfold Zmax Wt; linarith

lemma mz_one (x : X) : P.mz (fun _ => 1) x = 1 := by
  simp only [mz, mul_one]; exact P.row x

lemma Ex0 (x : X) : 0 ≤ P.Ex x := sum_nonneg fun y _ => mul_nonneg (L.β0 y)
  (mul_nonneg (P.f0 x y) (by linarith [L.v_le y]))

lemma Ex_le_one (x : X) : P.Ex x ≤ 1 := by
  calc P.Ex x ≤ ∑ y, L.β y * P.f x y := by
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (L.β0 y)
        have := mul_nonneg (P.f0 x y) (L.v0 y)
        linarith
    _ = 1 := P.row x

lemma excess_Zmax (x : X) :
    P.excess (Zmax L) x ≤ 387 / 1000 * P.Ex x + P.excess (fun _ => 1) x := by
  have h1 : ∀ x', max (P.K (Zmax L) x x' - P.c) 0
      ≤ (P.K (Zmax L) x x' - P.K (fun _ => 1) x x') + max (P.K (fun _ => 1) x x' - P.c) 0 := by
    intro x'
    have h2 : P.K (fun _ => 1) x x' ≤ P.K (Zmax L) x x' :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_le_Zmax y) (P.f0 x y)) (P.f0 x' y)) (L.β0 y)
    refine max_le ?_ ?_
    · linarith [le_max_left (P.K (fun _ => 1) x x' - P.c) 0]
    · linarith [le_max_right (P.K (fun _ => 1) x x' - P.c) 0]
  have h3 := sum_le_sum fun x' (_ : x' ∈ univ) => mul_le_mul_of_nonneg_left (h1 x') (L.α0 x')
  have e1 : ∑ x', L.α x' * ((P.K (Zmax L) x x' - P.K (fun _ => 1) x x')
        + max (P.K (fun _ => 1) x x' - P.c) 0)
      = P.mz (Zmax L) x - P.mz (fun _ => 1) x + P.excess (fun _ => 1) x := by
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, P.K_mean]; rfl
  have h4 : P.mz (Zmax L) x - P.mz (fun _ => 1) x ≤ 387 / 1000 * P.Ex x := by
    simp only [mz, Ex]
    rw [← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (Zmax_le (L := L) y) (mul_nonneg (L.β0 y) (P.f0 x y))
    linarith
  rw [e1] at h3
  change P.excess (Zmax L) x ≤ _ at h3
  linarith

lemma excess_two (x : X) : P.excess (fun _ => 1) x ≤ 1 - P.c * (1 + P.Ex x) / 2 := by
  have h := P.excess_le_div (Z := fun _ => 1) (fun _ => zero_le_one) x (le_refl (1 : ℝ))
    (P.mz_one x).le
  simp only [mul_one, div_one] at h
  rw [P.mz_one] at h
  have e : ∑ y, L.β y * (P.f x y * (1 - L.v y)) = (1 + P.Ex x) / 2 := by
    have e' : ∀ y, L.β y * (P.f x y * (1 - L.v y))
        = 1 / 2 * (L.β y * P.f x y) + 1 / 2 * (L.β y * (P.f x y * (1 - 2 * L.v y))) :=
      fun y => by ring
    simp only [e', sum_add_distrib, ← mul_sum, P.row]
    unfold Ex; ring
  rw [e] at h
  linarith

lemma excess_B (hc : P.c ≤ 14 / 25) (x : X) :
    P.excess (Zmax L) x ≤ (1 - P.c / 2) * Wt (2 * L.u x) := by
  have hu := L.u_le x
  have σ1 : (1 - 2 * L.u x) ^ 2 / (4 * (1 - L.u x)) * (4 * (1 - L.u x)) = (1 - 2 * L.u x) ^ 2 :=
    div_mul_cancel₀ _ (by linarith)
  have σ0 : 0 ≤ (1 - 2 * L.u x) ^ 2 / (4 * (1 - L.u x)) :=
    div_nonneg (sq_nonneg _) (by linarith)
  exact (P.excess_Zmax x).trans (ScalarB.main (L.u0 x) hu P.c0 hc (P.h0 x) (P.hs_le x)
    (P.Ex0 x) (P.Ex_le_one x) (P.Ex_le x) σ1 (P.excess_one x σ0 σ1) (P.excess_two x))

/-- **Hidden parent**, second class of weights. -/
theorem hidden_B {Z : Y → ℝ} (Z0 : ∀ y, 0 ≤ Z y) (Z1 : ∀ y, Z y ≤ Wt (1 - 2 * L.v y)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∃ W : X → ℝ, (∀ x, 0 ≤ W x) ∧ (∀ x, W x ≤ Wt (2 * L.u x)) ∧
      ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → (∑ y, L.β y * (Z y * P.adj p y ^ 2)) / 2
        ≤ θ * ((∑ x, L.α x * (W x * p x ^ 2)) / 2) + (1 - θ) * (∑ x, L.α x * p x) ^ 2 := by
  have c0 := P.c0
  have c1 := P.c1
  rcases le_total (14 / 25) P.c with hc | hc
  · refine ⟨1387 / 1000 * (1 - P.c), by linarith, by linarith, fun _ => 1, fun _ => zero_le_one,
      fun x => by unfold Wt; nlinarith [L.u0 x], fun p _ => ?_⟩
    have h1 : ∑ y, L.β y * (Z y * P.adj p y ^ 2) ≤ 1387 / 1000 * ∑ y, L.β y * P.adj p y ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      have h : Z y ≤ 1387 / 1000 := by
        have h1 := Zmax_le (L := L) y
        have h2 : Z y ≤ Zmax L y := Z1 y
        linarith [L.v0 y]
      have := mul_le_mul_of_nonneg_right h (mul_nonneg (L.β0 y) (sq_nonneg (P.adj p y)))
      linarith
    have h2 := P.variance p
    simp only [one_mul]
    have h3 := mul_nonneg (show 0 ≤ P.c - 14 / 25 by linarith) (sq_nonneg (∑ x, L.α x * p x))
    have h4 := sq_nonneg (∑ x, L.α x * p x)
    linarith
  · have t0 : 0 < 1 - P.c / 2 := by linarith
    refine ⟨1 - P.c / 2, t0.le, by linarith, fun x => P.excess (Zmax L) x / (1 - P.c / 2),
      fun x => div_nonneg (P.excess0 _ x) t0.le, fun x => ?_, fun p p0 => ?_⟩
    · rw [div_le_iff₀ t0]; linarith [P.excess_B hc x]
    · have h1 : ∑ y, L.β y * (Z y * P.adj p y ^ 2)
          ≤ ∑ y, L.β y * (Zmax L y * P.adj p y ^ 2) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Z1 y) (sq_nonneg _)) (L.β0 y)
      have h2 := P.hidden_split (Zmax L) p0
      have h3 : (1 - P.c / 2) * ∑ x, L.α x * (P.excess (Zmax L) x / (1 - P.c / 2) * p x ^ 2)
          = ∑ x, L.α x * (P.excess (Zmax L) x * p x ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        have q : P.excess (Zmax L) x / (1 - P.c / 2) * (1 - P.c / 2)
            = P.excess (Zmax L) x := div_mul_cancel₀ _ t0.ne'
        linear_combination (L.α x * p x ^ 2) * q
      have h4 : (1 - P.c / 2) * ((∑ x, L.α x
            * (P.excess (Zmax L) x / (1 - P.c / 2) * p x ^ 2)) / 2)
          = (∑ x, L.α x * (P.excess (Zmax L) x * p x ^ 2)) / 2 := by rw [← h3]; ring
      rw [h4]
      linarith

end Pot
end Link
end
end Thick
