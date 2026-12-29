import Weight.FinalRatio

/-! # Transfer with an arbitrary loss budget on the earlier interval -/

open Neutral
noncomputable section
namespace Weight

variable {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}

/-- The two positive margins transfer equality back to activity two.
Vanishing defect alone would allow more than one component. -/
theorem final_transfer (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    {b pre gain d s t : ℝ} (hl : 627973/1000000 ≤ b) (hu : b ≤ 63/100)
    (hp : LossOn G μ (1/2) (627973/1000000) pre)
    (hg : gain ≤ ratio G μ (1/2))
    (hzero : defect G μ = 0 → gain ≤ 0)
    (hm : gain - (pre + 289/100 * defect G μ * (b-627973/1000000)) =
      d * spareMass G μ + s * splitMass G μ)
    (hd : 0 < d) (hc : 0 < s) (ht : 2 ≤ t) (ht' : t ≤ act b) :
    ringZ (Fintype.card R) t * Real.exp (d * spareMass G μ + s * splitMass G μ) ≤ Z G μ t ∧
    (Z G μ t = ringZ (Fintype.card R) t ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G μ p) := by
  have hD := spareMass_nonneg (isSystem_partial hG)
  have hS := splitMass_nonneg (isSystem_partial hG)
  have h1 := mul_nonneg hd.le hD
  have h2 := mul_nonneg hc.le hS
  rw [← hm]
  refine LossOn.transfer hG hn (hp.trans (final_loss hG hn hl hu)) (by linarith)
    hg (by linarith) ?_ ht ht'
  intro he
  have hD' : spareMass G μ = 0 := (mul_eq_zero.mp
    (show d * spareMass G μ = 0 by linarith)).resolve_left hd.ne'
  have hS' : splitMass G μ = 0 := (mul_eq_zero.mp
    (show s * splitMass G μ = 0 by linarith)).resolve_left hc.ne'
  exact he ▸ hzero (by simp [defect, hD', hS'])

end Weight
