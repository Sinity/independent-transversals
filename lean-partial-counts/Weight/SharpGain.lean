import Weight.Main
import Weight.SharpGainOcc
import Weight.SharpGainIntegral

/-!
# A sharper early gain for binary conflicts

For at least three rows the logarithm of the total weight relative to the
ring at activity two dominates separate multiples of the unused load
and the mass of ordered splits. No comparison beyond this activity is used.
-/

open Finset Neutral
open scoped Classical

namespace Weight

/-- Two separate lower bounds integrated up to r = 1/2. -/
theorem ratio_sharp_gain_strong {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
    {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
    (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R) :
    14497 * spareMass G μ / 150000 + 38728591 * splitMass G μ / 3225600000 ≤ ratio G μ (1/2) := by
  have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have hμ := isSystem_partial hG
  refine Sharp.integrate ((continuousOn_ratio hG).mono ?_) ratio_zero ?_
  · intro r hr
    exact ⟨hr.1, by linarith [hr.2]⟩
  intro r hr h2
  have h1 : r < 1 := by linarith
  refine ⟨_, hasDerivAt_ratio hG hr h1, ?_⟩
  have ho := Sharp.occ_gain hr h2.le hG hn (t := act r) rfl
  have hmul : 0 ≤ (1+r)/(r*(1-r)) := div_nonneg (by linarith) (mul_nonneg hr.le (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ho hmul)
  have he : (1+r)/(r*(1-r)) * (1/act r) = (1-r^2)/r^2 := by
    have ha : 1-r ≠ 0 := by linarith
    unfold act
    field_simp
    ring
  rw [← mul_assoc _ (1/act r), he, mul_add, ← mul_assoc _ _ (spareMass G μ),
    ← mul_assoc _ _ (splitMass G μ)]
  exact add_le_add (mul_le_mul_of_nonneg_right (Sharp.spare_rate hr h2.le) (spareMass_nonneg hμ))
    (mul_le_mul_of_nonneg_right (Sharp.pair_rate hr h2.le) (splitMass_nonneg hμ))

/-- The two original target coefficients, in the same normalization. -/
theorem ratio_sharp_gain {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
    {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
    (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R) :
    87973 * spareMass G μ / 960000 + 78671 * splitMass G μ / 6720000 ≤ ratio G μ (1/2) := by
  have hμ := isSystem_partial hG
  linarith only [ratio_sharp_gain_strong hG hn, spareMass_nonneg hμ, splitMass_nonneg hμ]

/-- The equivalent log of a quotient at activity two. -/
theorem sharp_gain_at_two {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
    {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
    (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R) :
    14497 * spareMass G μ / 150000 + 38728591 * splitMass G μ / 3225600000 ≤
      Real.log (Z G μ 2 / ringZ (Fintype.card R) 2) := by
  have he : act (1/2) = 2 := by norm_num [act]
  have h := ratio_sharp_gain_strong hG hn
  rw [ratio, he] at h
  rw [Real.log_div (Z_pos hG.nonneg (by norm_num : (0 : ℝ) ≤ 2)).ne'
    (ringZ_pos (by norm_num : (0 : ℝ) ≤ 2)).ne']
  exact h

end Weight
