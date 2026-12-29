import Weight.FinalTransfer
import Weight.FinalPre
import Weight.SharpGain

/-! # Hard conflicts through activity 4.56632

The sixteen intervals consist of the fifteen pre-loss cells followed by
one final interval. Use a shorter final interval to retain more stability
at 4.562. The separate extension through 4.6 has an extra hypothesis.
-/

open Neutral
noncomputable section
namespace Weight

variable {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}

private theorem sharp_transfer (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    {b p d s t : ℝ} (hl : 627973/1000000 ≤ b) (hu : b ≤ 63/100)
    (hp : LossOn G μ (1/2) (627973/1000000) (p * defect G μ))
    (hd : d = 14497/150000 - 2*(p + 289/100*(b-627973/1000000)))
    (hs : s = 38728591/3225600000 - (p + 289/100*(b-627973/1000000)))
    (hd' : 0 < d) (hs' : 0 < s) (ht : 2 ≤ t) (ht' : t ≤ act b) :
    ringZ (Fintype.card R) t * Real.exp (d * spareMass G μ + s * splitMass G μ) ≤ Z G μ t ∧
    (Z G μ t = ringZ (Fintype.card R) t ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G μ p) := by
  refine final_transfer hG hn hl hu hp (ratio_sharp_gain_strong hG hn) ?_ ?_ hd' hs' ht ht'
  · unfold defect
    intro he
    linarith only [he, spareMass_nonneg (isSystem_partial hG), splitMass_nonneg (isSystem_partial hG)]
  · rw [hd, hs, defect]
    ring

/-- Exact margins for the shorter interval. -/
theorem final_4562 (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 4562/1000) :
    ringZ (Fintype.card R) t * Real.exp
      (11012339971/150000000000 * spareMass G μ +
        19711349503/50400000000000 * splitMass G μ) ≤ Z G μ t ∧
    (Z G μ t = ringZ (Fintype.card R) t ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G μ p) :=
  sharp_transfer hG hn (b := 628754/1000000) (by norm_num) (by norm_num) (pre_loss hG hn)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht (hu.trans (by norm_num [act]))

/-- Both coefficients remain strictly positive at the extended endpoint. -/
theorem final_456632 (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 456632/100000) :
    ringZ (Fintype.card R) t * Real.exp
      (10895294971/150000000000 * spareMass G μ +
        47789503/50400000000000 * splitMass G μ) ≤ Z G μ t ∧
    (Z G μ t = ringZ (Fintype.card R) t ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G μ p) :=
  sharp_transfer hG hn (b := 628889/1000000) (by norm_num) (by norm_num) (pre_loss hG hn)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht (hu.trans (by norm_num [act]))

/-- The lower bound, including one and two rows and activity zero. -/
theorem total_final_le [Nonempty R] (hG : IsSystem G μ) {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 456632/100000) :
    ringZ (Fintype.card R) t ≤ Z G μ t := by
  rcases le_total t 2 with h | h
  · exact total_ring_le hG ht (by linarith)
  by_cases hn : 3 ≤ Fintype.card R
  · refine le_trans ?_ (final_456632 hG hn h hu).1
    have hD := spareMass_nonneg (isSystem_partial hG)
    have hS := splitMass_nonneg (isSystem_partial hG)
    exact le_mul_of_one_le_right (ringZ_pos ht).le (Real.one_le_exp_iff.mpr (by positivity))
  · exact small hG (by omega) (by linarith)

/-- Equality for at least three rows and positive activity. -/
theorem total_final_eq_iff (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 456632/100000) :
    Z G μ t = ringZ (Fintype.card R) t ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G μ p := by
  rcases le_total t 2 with h | h
  · exact total_ring_eq_iff hG hn ht (by linarith)
  · exact (final_456632 hG hn h hu).2

/-- Conditional extension to the end of the final interval. It requires
an earlier loss coefficient of 0.00596, beyond the fifteen cells. -/
theorem final_46 (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    (hp : LossOn G μ (1/2) (627973/1000000) (596/100000 * defect G μ))
    {t : ℝ} (ht : 2 ≤ t) (hu : t ≤ 6300/1369) :
    ringZ (Fintype.card R) t * Real.exp
      (10951591/150000000 * spareMass G μ + 76044179/403200000000 * splitMass G μ) ≤ Z G μ t ∧
    (Z G μ t = ringZ (Fintype.card R) t ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G μ p) :=
  sharp_transfer hG hn (b := 63/100) (by norm_num) le_rfl hp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht (hu.trans (by norm_num [act]))

end Weight
