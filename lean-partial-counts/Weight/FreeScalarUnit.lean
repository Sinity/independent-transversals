import Weight.FreeScalarSigns

/-! # Unit-bucket propagation with a rational slack term -/

noncomputable section
namespace Weight.FreeScalar

def f (z a A : ℝ) := (a-A)/(z+2*A)
def alpha (z u b : ℝ) := (z+(2-u)*b)/(z+u+(2-u)*b)

def Child (z p u b ε : ℝ) : Prop :=
  21/1000 ≤ b ∧ b ≤ p ∧ 37/100 ≤ p ∧ (2-u)*f z p b ≤ ε

variable {z a p b A D u v ε : ℝ}

theorem lo_pos : 0 < lo := by norm_num [lo]
theorem hi_pos : 0 < hi := by norm_num [hi]

theorem f_sub (hz : 0 < z) (hA : 0 ≤ A) (hD : 0 ≤ D) (a : ℝ) :
    f z a A - f z a D = (z+2*a)*(D-A)/((z+2*A)*(z+2*D)) := by
  unfold f
  field_simp
  ring

theorem f_anti (hz : 0 < z) (ha : 0 ≤ a) (hD : 0 ≤ D) (h : D ≤ A) :
    f z a A ≤ f z a D := by
  rw [← sub_nonpos, f_sub hz (hD.trans h) hD]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
    (by have := hD.trans h; positivity)

theorem f_nonneg (hz : 0 < z) (hb : 0 ≤ b) (hbp : b ≤ p) : 0 ≤ f z p b :=
  div_nonneg (sub_nonneg.mpr hbp) (by positivity)

theorem budget_caps {q X : ℝ} (h : Budget a p q X) :
    a ≤ 436/1000 ∧ p ≤ 55/100 ∧ 54/100 ≤ q := by
  rcases h with ⟨ha,hp,rfl,_⟩ | ⟨ha,hp,rfl,_⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith

/-- After replacing z by its outward endpoints the comparison is affine
in b. Check the two ends of [0,p]. -/
private theorem unit_den (hz : lo ≤ z) (hz' : z ≤ hi) (hp : 37/100 ≤ p)
    (hp' : p ≤ 55/100) (hb : 0 ≤ b) (hbp : b ≤ p) :
    z+2*b+45/100*(p-b) ≤
      4/10*(z+1+p)*(z*(z+3)+(z+2)*b) := by
  have hp0 : 0 < p := by linarith
  have hl := lo_pos
  have h0 : hi+45/100*p ≤ 4/10*(lo+1+p)*(lo*(lo+3)) := by
    unfold lo hi
    linarith
  have h1 : hi+2*p ≤ 4/10*(lo+1+p)*(lo*(lo+3)+(lo+2)*p) := by
    unfold lo hi
    nlinarith only [hp, sq_nonneg (p-37/100)]
  calc
    _ ≤ hi+2*b+45/100*(p-b) := by gcongr
    _ ≤ 4/10*(lo+1+p)*(lo*(lo+3)+(lo+2)*b) := by
      apply le_of_mul_le_mul_left _ hp0
      linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hbp),
        mul_le_mul_of_nonneg_left h1 hb]
    _ ≤ _ := by
      gcongr

theorem unit_bound (hz : lo ≤ z) (hz' : z ≤ hi) (hp : 37/100 ≤ p)
    (hp' : p ≤ 55/100) (hb : 0 ≤ b) (hbp : b ≤ p)
    (ha : a = 1-1/(1+z+p)) :
    f z a ((z+b)/(z+1+b)) ≤ (4/10)*f z p b/(1+45/100*f z p b) := by
  have hz0 := lo_pos.trans_le hz
  have hp0 := hb.trans hbp
  have he : f z a ((z+b)/(z+1+b)) =
      (p-b)/((z+1+p)*(z*(z+3)+(z+2)*b)) := by
    rw [f, ha]
    field_simp
    ring
  have hf := f_nonneg hz0 hb hbp
  rw [he, div_le_div_iff₀ (by positivity) (by positivity), f]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (unit_den hz hz' hp hp' hb hbp)
    (sub_nonneg.mpr hbp)]

theorem square_slack {e : ℝ} (he : 0 ≤ e) (hv : 0 ≤ v) (hv' : v ≤ 45/100) :
    (4/10)*e/(1+45/100*e) ≤ (4/10)*(1-v^2)*e+26/1000*v := by
  have h : v^3 ≤ 117/1000*(1-v^2) := by
    nlinarith only [pow_le_pow_left₀ hv hv' 3, pow_le_pow_left₀ hv hv' 2]
  have hd : 0 < 1-v^2 := by nlinarith
  have hs : v^2*e ≤ 45/100*(1-v^2)*e^2+65/1000*v := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [sq_nonneg (90/100*(1-v^2)*e-v^2), mul_le_mul_of_nonneg_left h hv]
  rw [div_le_iff₀ (by positivity)]
  linarith only [hs, mul_nonneg hv he]

theorem unit_propagation (hz : lo ≤ z) (hz' : z ≤ hi) (hp : 37/100 ≤ p)
    (hp' : p ≤ 55/100) (hb : 0 ≤ b) (hbp : b ≤ p)
    (ha : a = 1-1/(1+z+p)) (hu : 55/100 ≤ u) (hu' : u ≤ 1)
    (he : (2-u)*f z p b ≤ ε) :
    f z a ((z+b)/(z+1+b)) ≤ 4/10*(u*ε)+26/1000*(1-u) := by
  have hf := f_nonneg (lo_pos.trans_le hz) hb hbp
  refine (unit_bound hz hz' hp hp' hb hbp ha).trans
    ((square_slack hf (sub_nonneg.mpr hu') (by linarith)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ u)]

/-- Concavity after clearing the affine denominator. Works even if the
interval degenerates to one point. -/
theorem interpolate {q C d K V : ℝ} (hz : 0 < z) (hq : 0 ≤ q) (hA : 0 ≤ A)
    (hd : 0 ≤ d) (hK : 0 ≤ K) (hV : K ≤ V)
    (h0 : f z a A ≤ C) (h1 : f z a (A+d*V) ≤ C-q*V) :
    f z a (A+d*K) ≤ C-q*K := by
  have hV0 := hK.trans hV
  rcases hV0.eq_or_lt with h | h
  · have := le_antisymm (hV.trans h.ge) hK
    simpa [this] using h0
  rw [f, div_le_iff₀ (by positivity)] at h0 h1 ⊢
  apply le_of_mul_le_mul_left _ h
  linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hV),
    mul_le_mul_of_nonneg_left h1 hK,
    mul_nonneg (mul_nonneg (mul_nonneg hq hd) (mul_nonneg hK hV0)) (sub_nonneg.mpr hV)]

end Weight.FreeScalar
