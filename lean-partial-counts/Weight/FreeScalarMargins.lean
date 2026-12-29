import Weight.FreeScalarRows
import Weight.FreeScalarLift

/-! # Exact margins for the log saving and the secondary error -/

noncomputable section
namespace Weight.FreeScalar

variable {z a u B d C w x E v : ℝ}

/-- The residual quadratic after removing a double zero at the origin. -/
theorem logUpper_saving (hu : 0 ≤ u) (hu' : u ≤ 45/100) :
    logUpper (4603/1000*u) ≤ 4603/1000*u-4*u^2 := by
  let t : ℝ := 4603/1000
  have ht : 0 < t := by unfold t; norm_num
  have h : 0 ≤ 15*t^2-120 + u*(8*t^3-144*t) - 36*t^2*u^2 := by
    unfold t
    linarith only [hu, pow_le_pow_left₀ hu hu' 2]
  change logUpper (t*u) ≤ t*u-4*u^2
  rw [logUpper, div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (sq_nonneg u) h]

/-- Derivative of the rational log majorant minus that of log (1+x). -/
theorem log_deriv_sign (hx : 0 ≤ x) :
    0 ≤ ((1*(x*x+21*x+30)+x*(1*x+x*1+21*1))*(9*x*x+36*x+30) -
      x*(x*x+21*x+30)*((9*1*x+9*x*1)+36*1))/(9*x*x+36*x+30)^2 - 1/(1+x) := by
  field_simp
  linarith only [pow_nonneg hx 5]

/-- The negative of P'+P. -/
theorem pade_deriv_sign (hx : 0 ≤ x) :
    0 ≤ -((( -(36*1) + (9*1*x+9*x*1) - ((1*x+x*1)*x+x*x*1))*Box.pd x -
      Box.pn x*(24*1+(3*1*x+3*x*1)))/(Box.pd x)^2 + pade x) := by
  change 0 ≤ -(((-(36*1)+(9*1*x+9*x*1)-((1*x+x*1)*x+x*x*1))*(60+24*x+3*x*x) -
    (60-36*x+9*x*x-x*x*x)*(24*1+(3*1*x+3*x*1)))/(60+24*x+3*x*x)^2 +
    (60-36*x+9*x*x-x*x*x)/(60+24*x+3*x*x))
  field_simp
  linarith only [pow_nonneg hx 5]

theorem slope_sign (hz : 0 < z) (ha : 0 ≤ a) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hB : z+2*a ≤ B) :
    (z+2*a)*w/(z+2*(d+w))^2 ≤ B/(8*(z+2*d)) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (by positivity : 0 ≤ z+2*a) (sq_nonneg (z+2*d-2*w)),
    mul_le_mul_of_nonneg_right hB (sq_nonneg (z+2*(d+w)))]

theorem penalty_le (hz : lo ≤ z) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (hxd : x ≤ 2*d) (hE : 0 ≤ E) (hE' : E ≤ 2*(137/100)*v) :
    B/(8*(z+2*d))*(95/100*E) ≤ 4/10*E+penalty B x*v := by
  have hm : 95/100*B/(8*(z+2*d)) ≤ slope B x := by
    unfold slope
    have := lo_pos
    gcongr
  have h₀ : 0 ≤ max 0 (slope B x-4/10) := le_max_left _ _
  have h₁ : slope B x-4/10 ≤ max 0 (slope B x-4/10) := le_max_right _ _
  rw [show B/(8*(z+2*d))*(95/100*E) = 95/100*B/(8*(z+2*d))*E by ring]
  unfold penalty
  linarith only [mul_le_mul_of_nonneg_right hm hE,
    mul_le_mul_of_nonneg_right h₁ hE, mul_le_mul_of_nonneg_left hE' h₀]

theorem diffuse_cancel (hz : 0 < z) (ha : 0 ≤ a) (C : ℝ) :
    (hi+2*a)/(8*(z+2*0))*(8*z/(hi+2*a)*C) = C := by
  have := hi_pos
  field_simp
  ring

end Weight.FreeScalar
