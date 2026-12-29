import Weight.SharpGainRates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Integrating the two rate polynomials on the closed half interval

The derivative is required only in the open interval. Continuity supplies
the value at zero, where the rational rate formula would be singular.
-/

open Set

namespace Weight.Sharp

noncomputable section

def sparePrimitive (r : ℝ) : ℝ :=
  (9954/2*r^2 + 837/3*r^3 - 26056/4*r^4 + 20068/5*r^5 - 11888/6*r^6)/10000

def pairPrimitive (r : ℝ) : ℝ :=
  (9689/3*r^3 - 11282/4*r^4 - 96984/5*r^5 + 537255/6*r^6 - 1406032/7*r^7 +
    1705030/8*r^8 - 753935/9*r^9)/10000

theorem spare_deriv (r : ℝ) : HasDerivAt sparePrimitive (r*sparePoly r) r := by
  have ha := ((hasDerivAt_pow 2 r).const_mul (9954/2)).add ((hasDerivAt_pow 3 r).const_mul (837/3))
  have hb := (ha.sub ((hasDerivAt_pow 4 r).const_mul (26056/4))).add
    ((hasDerivAt_pow 5 r).const_mul (20068/5))
  have hc := (hb.sub ((hasDerivAt_pow 6 r).const_mul (11888/6))).div_const 10000
  refine hc.congr_deriv ?_
  unfold sparePoly
  push_cast
  ring

theorem pair_deriv (r : ℝ) : HasDerivAt pairPrimitive (r^2*pairPoly r) r := by
  have ha := ((hasDerivAt_pow 3 r).const_mul (9689/3)).sub ((hasDerivAt_pow 4 r).const_mul (11282/4))
  have hb := (ha.sub ((hasDerivAt_pow 5 r).const_mul (96984/5))).add
    ((hasDerivAt_pow 6 r).const_mul (537255/6))
  have hc := (hb.sub ((hasDerivAt_pow 7 r).const_mul (1406032/7))).add
    ((hasDerivAt_pow 8 r).const_mul (1705030/8))
  have hd := (hc.sub ((hasDerivAt_pow 9 r).const_mul (753935/9))).div_const 10000
  refine hd.congr_deriv ?_
  unfold pairPoly
  push_cast
  ring

theorem primitive_half :
    sparePrimitive (1/2) = 14497/150000 ∧ pairPrimitive (1/2) = 38728591/3225600000 := by
  norm_num [sparePrimitive, pairPrimitive]

theorem integrate {f : ℝ → ℝ} {D S : ℝ}
    (hc : ContinuousOn f (Icc 0 (1/2))) (hz : f 0 = 0)
    (hd : ∀ r : ℝ, 0 < r → r < 1/2 →
      ∃ v, HasDerivAt f v r ∧ r*sparePoly r*D + r^2*pairPoly r*S ≤ v) :
    14497 * D / 150000 + 38728591 * S / 3225600000 ≤ f (1/2) := by
  let g (r : ℝ) := sparePrimitive r * D + pairPrimitive r * S
  have hg (r : ℝ) : HasDerivAt g (r*sparePoly r*D + r^2*pairPoly r*S) r :=
    ((spare_deriv r).mul_const D).add ((pair_deriv r).mul_const S)
  have mono : MonotoneOn (fun r => f r - g r) (Icc 0 (1/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hc.sub fun r _ => (hg r).continuousAt.continuousWithinAt) ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      obtain ⟨_, h, _⟩ := hd r hr.1 hr.2
      exact (h.sub (hg r)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      obtain ⟨_, h, hv⟩ := hd r hr.1 hr.2
      change 0 ≤ deriv (f-g) r
      rw [(h.sub (hg r)).deriv]
      exact sub_nonneg.mpr hv
  have h0 : (0 : ℝ) ≤ 1/2 := by norm_num
  have ht := mono (left_mem_Icc.mpr h0) (right_mem_Icc.mpr h0) h0
  have he : g 0 = 0 := by norm_num [g, sparePrimitive, pairPrimitive]
  change f 0 - g 0 ≤ f (1/2) - g (1/2) at ht
  rw [hz, he] at ht
  dsimp only [g] at ht
  rw [primitive_half.1, primitive_half.2] at ht
  linarith

end

end Weight.Sharp
