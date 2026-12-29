import Worst.Sharp

/-!
# The jump of the worst value

`curve x = 1 / x - 2 exp (-x)` has the solutions `b = exp (-x)` of `curve x = 1 / t`. It decreases up to the
point `X` with `exp X = 2 X ^ 2`, increases, and decreases again. The largest `b` belongs to the smallest `x`.
-/

open Set Neutral

namespace Worst

noncomputable def curve (x : ℝ) : ℝ := 1/x - 2*Real.exp (-x)

lemma curve_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt curve (Real.exp (-x) * (2*x^2 - Real.exp x) / x^2) x := by
  have h1 := (hasDerivAt_inv hx.ne').sub (((hasDerivAt_neg x).exp).const_mul 2)
  have e : curve = fun x ↦ x⁻¹ - 2*Real.exp (-x) := by funext y; rw [curve, one_div]
  rw [e]
  refine h1.congr_deriv ?_
  have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  field_simp
  linear_combination this

/-- `exp x / x ^ 2` decreases up to `2` and increases after it. -/
lemma ratio_anti {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 2) :
    Real.exp y * x^2 < Real.exp x * y^2 := by
  have h0 : 0 < y := hx.trans hxy
  have h1 := Real.add_one_lt_exp (show -((y-x)/2) ≠ 0 by linarith)
  have hp := Real.exp_pos (-((y-x)/2))
  have e : Real.exp x = Real.exp y * Real.exp (-((y-x)/2))^2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h2 : x < Real.exp (-((y-x)/2)) * y := by nlinarith
  have h3 : x^2 < (Real.exp (-((y-x)/2)) * y)^2 := pow_lt_pow_left₀ h2 hx.le two_ne_zero
  rw [e, mul_assoc, ← mul_pow]
  exact mul_lt_mul_of_pos_left h3 (Real.exp_pos y)

lemma ratio_mono {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.exp x * y^2 ≤ Real.exp y * x^2 := by
  have h1 := Real.add_one_le_exp ((y-x)/2)
  have e : Real.exp y = Real.exp x * Real.exp ((y-x)/2)^2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have h2 : y ≤ Real.exp ((y-x)/2) * x := by nlinarith
  have h3 : y^2 ≤ (Real.exp ((y-x)/2) * x)^2 := pow_le_pow_left₀ (by linarith) h2 2
  rw [e, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos x).le

lemma curve_cont {a b : ℝ} (ha : 0 < a) : ContinuousOn curve (Icc a b) := fun x hx ↦
  (curve_deriv (ha.trans_le hx.1)).continuousAt.continuousWithinAt

lemma curve_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ∀ x ∈ Ioo a b, 2*x^2 < Real.exp x) : curve b < curve a := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) (curve_cont ha) (fun x hx ↦ ?_)
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  rw [interior_Icc] at hx
  have h0 : 0 < x := ha.trans hx.1
  rw [(curve_deriv h0).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith [h x hx]))
    (by positivity)

lemma curve_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, Real.exp x ≤ 2*x^2) : curve a ≤ curve b := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (curve_cont ha)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  · rw [interior_Icc] at hx
    exact (curve_deriv (ha.trans hx.1)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [(curve_deriv (ha.trans hx.1)).deriv]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [h x hx])) (by positivity)

/-- The point where the smallest solution disappears. -/
theorem exists_corner : ∃ X : ℝ, 14879/10000 < X ∧ X < 1488/1000 ∧ Real.exp X = 2*X^2 := by
  have hc : ContinuousOn (fun x : ℝ ↦ 2*x^2 - Real.exp x) (Icc (14879/10000) (1488/1000)) := by
    fun_prop
  have ha : 2*(14879/10000 : ℝ)^2 - Real.exp (14879/10000) < 0 := by
    have h := Real.sum_le_exp_of_nonneg (x := 14879/10000) (by norm_num) 12
    refine sub_neg.mpr (lt_of_lt_of_le ?_ h)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hb : 0 < 2*(1488/1000 : ℝ)^2 - Real.exp (1488/1000) := by
    have e : Real.exp (1488/1000) = Real.exp (744/1000)^2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h := Real.exp_bound' (x := 744/1000) (by norm_num) (by norm_num) (n := 10) (by norm_num)
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le h 2
    rw [e]
    refine sub_pos.mpr (h2.trans_lt ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  obtain ⟨X, hX, h0⟩ := intermediate_value_Ioo (by norm_num) hc ⟨ha, hb⟩
  exact ⟨X, hX.1, hX.2, by simp only at h0; linarith⟩

/-- Solutions are points of the curve. -/
lemma curve_of_sol {z b : ℝ} (hz : 0 < z) (hb : b ∈ Sol z) :
    0 < -Real.log b ∧ curve (-Real.log b) = z ∧ b = Real.exp (-(-Real.log b)) := by
  have h0 := hb.1
  have hzb : 0 < z+2*b := by positivity
  have e : -Real.log b = 1/(z+2*b) := by
    conv_lhs => rw [hb.2]
    rw [Real.log_exp]; ring
  refine ⟨by rw [e]; positivity, ?_, by rw [neg_neg, Real.exp_log h0]⟩
  rw [curve, neg_neg, Real.exp_log h0, e, one_div_one_div]
  ring

lemma exp_bound_37 : Real.exp (-(37/10 : ℝ)) < 2474/100000 := by
  have e : Real.exp (37/10 : ℝ) = Real.exp (37/40)^4 := by rw [← Real.exp_nat_mul]; norm_num
  have h := Real.sum_le_exp_of_nonneg (x := 37/40) (by norm_num) 10
  have h2 := pow_le_pow_left₀ (by positivity) h 4
  rw [← e] at h2
  have h3 : (40.43 : ℝ) < Real.exp (37/10) := by
    refine lt_of_lt_of_le ?_ h2
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  refine lt_trans ?_ h3
  norm_num

/-- **The jump.** Let `exp X = 2 X ^ 2` with `X` near `1.488` and `t₀ = X ^ 2 / (X - 1)`. At `t₀` the worst value
is `1 / X > 0.67`. For all larger activities it is below `0.19`. -/
theorem jump : ∃ X t₀ : ℝ, 14879/10000 < X ∧ X < 1488/1000 ∧ Real.exp X = 2*X^2 ∧ t₀ = X^2/(X-1) ∧
    4.5371 < t₀ ∧ t₀ < 4.5376 ∧ IsGLB (rowValues t₀) (1/X) ∧ 0.67 < 1/X ∧
      ∀ t, t₀ < t → ∃ v < 0.19, IsGLB (rowValues t) v := by
  obtain ⟨X, h1, h2, h3⟩ := exists_corner
  obtain ⟨τ, -, hτ, -, hw⟩ := worst_row
  have hX : 0 < X := by linarith
  have hX1 : 0 < X - 1 := by linarith
  have b1 : 4.5371 < X^2/(X-1) := by rw [lt_div_iff₀ hX1]; nlinarith
  have b2 : X^2/(X-1) < 4.5376 := by rw [div_lt_iff₀ hX1]; nlinarith
  have ez : 1/(X^2/(X-1)) = (X-1)/X^2 := one_div_div _ _
  have ee : Real.exp (-X) = 1/(2*X^2) := by rw [Real.exp_neg, h3, one_div]
  have ec : curve X = (X-1)/X^2 := by rw [curve, ee]; field_simp
  -- before `X` the curve decreases
  have before (x : ℝ) (hx : x ∈ Ioo 0 X) : 2*x^2 < Real.exp x := by
    have := ratio_anti hx.1 hx.2 (by linarith)
    rw [h3] at this
    nlinarith [hx.1, sq_pos_of_pos hX]
  have after (x : ℝ) (hx : X ≤ x) (hx2 : x ≤ 2) : Real.exp x ≤ 2*x^2 := by
    rcases hx.eq_or_lt with rfl | hx
    · exact h3.le
    have := ratio_anti hX hx hx2
    rw [h3] at this
    nlinarith [sq_pos_of_pos hX]
  refine ⟨X, _, h1, h2, h3, rfl, b1, b2, ?_, ?_, fun t ht ↦ ?_⟩
  · obtain ⟨b, hb, hG, -⟩ := hw (X^2/(X-1)) (by linarith)
    have hz : 0 < 1/(X^2/(X-1)) := by positivity
    have hs : Real.exp (-X) ∈ Sol (1/(X^2/(X-1))) := by
      refine ⟨Real.exp_pos _, ?_⟩
      congr 1
      rw [ez, ee]
      field_simp
      ring
    have he : b = Real.exp (-X) := by
      refine le_antisymm ?_ (hb.2 hs)
      obtain ⟨c1, c2, c3⟩ := curve_of_sol hz hb.1
      rw [c3, Real.exp_le_exp, neg_le_neg_iff]
      by_contra hn
      push Not at hn
      have := curve_strictAnti c1 hn fun x hx ↦ before x ⟨c1.trans hx.1, hx.2⟩
      rw [c2, ec, ez] at this
      exact lt_irrefl _ this
    convert hG using 1
    rw [he, ez, ee]
    field_simp
    ring
  · rw [lt_div_iff₀ hX]; linarith
  · have ht0 : 0 < t := by linarith
    obtain ⟨b, hb, hG, -⟩ := hw t (by linarith)
    have hz : 0 < 1/t := by positivity
    obtain ⟨c1, c2, c3⟩ := curve_of_sol hz hb.1
    set x := -Real.log b
    have hlt : 1/t < (X-1)/X^2 := by
      rw [← ez]; exact one_div_lt_one_div_of_lt (by linarith) ht
    have hzX : (X-1)/X^2 < 0.22042 := by
      rw [← ez, div_lt_iff₀ (by linarith)]; linarith
    have hbig : 37/10 < x := by
      by_contra hn
      push Not at hn
      have : curve X ≤ curve x := by
        rcases le_total x X with hxX | hxX
        · rcases hxX.eq_or_lt with h | h
          · rw [h]
          · exact (curve_strictAnti c1 h fun y hy ↦ before y ⟨c1.trans hy.1, hy.2⟩).le
        by_cases hd : Real.exp x ≤ 2*x^2
        · refine curve_mono hX hxX fun y hy ↦ ?_
          rcases le_total y 2 with hy2 | hy2
          · exact after y hy.1.le hy2
          · have := ratio_mono hy2 hy.2.le
            nlinarith [sq_pos_of_pos c1, sq_nonneg y]
        · push Not at hd
          have hx2 : 2 < x := by
            by_contra hx2
            exact hd.not_ge (after x hxX (not_lt.mp hx2))
          have e37 := exp_bound_37
          have h37 : 0.22042 < curve (37/10) := by unfold curve; norm_num; linarith
          have : curve (37/10) ≤ curve x := by
            rcases hn.eq_or_lt with h | h
            · rw [h]
            refine (curve_strictAnti c1 h fun y hy ↦ ?_).le
            have := ratio_mono hx2.le hy.1.le
            have hy0 : 0 < y^2 := by have := c1.trans hy.1; positivity
            nlinarith [sq_pos_of_pos c1]
          rw [ec]
          linarith
      rw [ec, c2] at this
      linarith
    refine ⟨_, ?_, hG⟩
    have hb0 := hb.1.1
    have e : 2*b/(1/t+2*b) = 2*x*Real.exp (-x) := by
      rw [← c2, curve, ← c3]
      field_simp
      ring
    rw [e]
    have g1 := Real.add_one_le_exp (x-37/10)
    have g2 : Real.exp (-(37/10 : ℝ)) = Real.exp (-x) * Real.exp (x-37/10) := by
      rw [← Real.exp_add]; ring_nf
    have g3 := exp_bound_37
    have g4 : x * Real.exp (-x) ≤ 37/10 * Real.exp (-(37/10 : ℝ)) := by
      rw [g2]
      have := Real.exp_pos (-x)
      nlinarith [mul_le_mul_of_nonneg_left g1 this.le]
    norm_num
    linarith

end Worst
