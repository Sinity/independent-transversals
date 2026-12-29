import Weight.FreeScalarMargins
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Two rational envelopes and one log-scale Lipschitz bound -/

noncomputable section
namespace Weight.FreeScalar
open Real

private theorem from_zero {g : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 ≤ x → ∃ d, HasDerivAt g d x ∧ 0 ≤ d)
    {s : ℝ} (hs : 0 ≤ s) : g 0 ≤ g s := by
  have hm : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro x hx
      obtain ⟨_,h,_⟩ := hd x hx
      exact h.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_,h,_⟩ := hd x (interior_subset hx)
      exact h.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,h,hn⟩ := hd x (interior_subset hx)
      rw [h.deriv]
      exact hn
  exact hm (le_refl (0 : ℝ)) hs hs

theorem log_upper {s : ℝ} (hs : 0 ≤ s) : log (1+s) ≤ logUpper s := by
  have h : logUpper 0 - log (1+0) ≤ logUpper s - log (1+s) := by
    refine from_zero (g := fun x => logUpper x - log (1+x)) ?_ hs
    intro x hx
    have I := hasDerivAt_id' x
    have n := I.mul (((I.mul I).add (I.const_mul 21)).add_const 30)
    have d := (((I.const_mul 9).mul I).add (I.const_mul 36)).add_const 30
    have den : 9*x*x+36*x+30 ≠ 0 := by positivity
    have lg := (I.const_add 1).log (by change 1+x ≠ 0; positivity)
    exact ⟨_, (n.div d den).sub lg, log_deriv_sign hx⟩
  simpa [logUpper] using h

theorem pade_lower {s : ℝ} (hs : 0 ≤ s) : pade s ≤ exp (-s) := by
  have h : -(pade 0*exp 0) ≤ -(pade s*exp s) := by
    refine from_zero (g := fun x => -(pade x*exp x)) ?_ hs
    intro x hx
    have I := hasDerivAt_id' x
    have n := (((I.const_mul 36).const_sub 60).add ((I.const_mul 9).mul I)).sub
      ((I.mul I).mul I)
    have d := ((I.const_mul 24).const_add 60).add ((I.const_mul 3).mul I)
    have dh := ((n.div d (pd_pos hx).ne').mul (hasDerivAt_exp x)).neg
    refine ⟨_, dh, ?_⟩
    change 0 ≤ -(((-(36*1)+(9*1*x+9*x*1)-((1*x+x*1)*x+x*x*1))*Box.pd x -
      Box.pn x*(24*1+(3*1*x+3*x*1)))/(Box.pd x)^2 * exp x + pade x * exp x)
    rw [← add_mul, ← neg_mul]
    exact mul_nonneg (pade_deriv_sign hx) (exp_pos x).le
  have h0 : pade 0 = 1 := by
    change (60-36*0+9*0*0-0*0*0 : ℝ)/(60+24*0+3*0*0) = 1
    norm_num
  rw [h0, exp_zero, one_mul, neg_le_neg_iff] at h
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact h

/-- Add a nonnegative amount s to the negative exponent of the moving
part w. The stationary part d is retained in the denominator. -/
theorem log_slope {z a d w B s : ℝ} (hz : 0 < z) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hw : 0 ≤ w) (hB : z+2*a ≤ B) (hs : 0 ≤ s) :
    f z a (d+w*exp (-s)) ≤ f z a (d+w)+B/(8*(z+2*d))*s := by
  let c := B/(8*(z+2*d))
  have h : c*0-f z a (d+w*exp (-0)) ≤ c*s-f z a (d+w*exp (-s)) := by
    refine from_zero (g := fun x => c*x - f z a (d+w*exp (-x))) ?_ hs
    intro x _
    have I := hasDerivAt_id' x
    have y : HasDerivAt (fun t => d+w*exp (-t)) (-(w*exp (-x))) x := by
      exact (((I.neg.exp.const_mul w).const_add d)).congr_deriv (by simp)
    have hy : 0 ≤ w*exp (-x) := by positivity
    have den : z+2*(d+w*exp (-x)) ≠ 0 := by positivity
    have df : HasDerivAt (fun t => f z a (d+w*exp (-t)))
        ((z+2*a)*(w*exp (-x))/(z+2*(d+w*exp (-x)))^2) x := by
      refine ((y.const_sub a).div ((y.const_mul 2).const_add z) den).congr_deriv ?_
      ring
    exact ⟨_, (I.const_mul c).sub df, sub_nonneg.mpr (by
      rw [mul_one]
      exact slope_sign hz ha hd hy hB)⟩
  rw [neg_zero, exp_zero, mul_one, mul_zero] at h
  unfold c at h
  linarith only [h]

end Weight.FreeScalar
