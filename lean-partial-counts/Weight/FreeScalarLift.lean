import Weight.FreeScalarPrimary

/-! # Outward rounding in the dominant comparison

Here v is the mass left over after the dominant row. The two exponential
factors e and d at zero secondary error are bounded from below by Padé
fractions. The estimates retain a factor v even at the unit bucket.
-/

noncomputable section
namespace Weight.FreeScalar

def vac (z v : ℝ) := z/(z+(1-v))
def excess (z v b : ℝ) := alpha z (1-v) b - vac z v
def base (z b : ℝ) := (z+b)/(z+1+b)
def alloc (z v b e d K : ℝ) := vac z v*e + excess z v b*d*(1+4*K)

variable {z v b e d k B q a : ℝ}

private theorem round_product {s t : ℝ} (hz : lo ≤ z) (hz' : z ≤ hi)
    (hs : 55/100 ≤ s) (ht : 55/100 ≤ t) :
    99/100*((z+s)*(z+t)) ≤ (lo+s)*(lo+t) := by
  unfold lo hi at *
  have h₁ : 995/1000*(z+s) ≤ 2173/10000+s := by linarith
  have h₂ : 995/1000*(z+t) ≤ 2173/10000+t := by linarith
  have hx : 0 ≤ z+s := by linarith
  have hy : 0 ≤ z+t := by linarith
  linarith only [mul_le_mul h₁ h₂ (by positivity) (by linarith), mul_nonneg hx hy]

theorem vac_pos (hz : lo ≤ z) (hv' : v ≤ 45/100) : 0 < vac z v :=
  div_pos (lo_pos.trans_le hz) (by linarith [lo_pos])

theorem vac_bounds (hz : lo ≤ z) (hz' : z ≤ hi) (hv' : v ≤ 45/100) :
    lo/L v ≤ vac z v ∧ vac z v ≤ hi/L v := by
  have := lo_pos
  have := hi_pos
  have h : 0 < 1-v := by linarith
  have hz0 := lo_pos.trans_le hz
  constructor
  · rw [vac, div_le_div_iff₀ (L_pos hv') (by positivity)]
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hz h.le]
  · unfold vac L
    gcongr

theorem base_bounds (hz : lo ≤ z) (hb : 0 ≤ b) :
    0 < (lo+b)/N b ∧ (lo+b)/N b ≤ base z b := by
  have := lo_pos
  have := lo_pos.trans_le hz
  refine ⟨div_pos (by positivity) (N_pos hb), ?_⟩
  rw [base, div_le_div_iff₀ (N_pos hb) (by positivity)]
  unfold N
  linarith only [hz]

theorem excess_bounds (hz : lo ≤ z) (hz' : z ≤ hi) (hv : 0 ≤ v) (hv' : v ≤ 45/100)
    (hb : 0 ≤ b) : 99/100*j v b ≤ excess z v b ∧ excess z v b ≤ j v b := by
  have hz0 := lo_pos.trans_le hz
  have hL := L_pos hv'
  have hM := M_pos hv hv' hb
  have hu : 0 < 1-v := by linarith
  have hm : 0 < 2-(1-v) := by linarith
  have hn : 0 ≤ (1-v*v)*b := mul_nonneg (by nlinarith) hb
  have h : excess z v b = (1-v*v)*b/((z+(1-v))*(z+(1-v)+(1+v)*b)) := by
    unfold excess alpha vac
    field_simp
    ring
  rw [h, j]
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hr := round_product hz hz' (s := 1-v) (t := 1-v+(1+v)*b)
      (by linarith) (by linarith [mul_nonneg (by linarith : 0 ≤ 1+v) hb])
    unfold M L
    linarith only [mul_le_mul_of_nonneg_left hr hn]
  · unfold M L
    have := lo_pos
    gcongr

theorem alpha_gain (hz : lo ≤ z) (hz' : z ≤ hi) (hv : 0 ≤ v) (hv' : v ≤ 45/100)
    (hb : 0 ≤ b) :
    v*(99/100*(lo+2*b)/(N b*M v b)) ≤ alpha z (1-v) b - base z b := by
  have hz0 := lo_pos.trans_le hz
  have hN := N_pos hb
  have hM := M_pos hv hv' hb
  have hu : 0 < 1-v := by linarith
  have hm : 0 < 2-(1-v) := by linarith
  have h : alpha z (1-v) b - base z b =
      v*((z+2*b)/((z+1+b)*(z+(1-v)+(1+v)*b))) := by
    unfold alpha base
    field_simp
    ring
  rw [h]
  apply mul_le_mul_of_nonneg_left _ hv
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hr := round_product hz hz' (s := 1+b) (t := 1-v+(1+v)*b) (by linarith)
    (by linarith [mul_nonneg (by linarith : 0 ≤ 1+v) hb])
  have := lo_pos
  have hs := mul_le_mul_of_nonneg_right (show lo+2*b ≤ z+2*b by gcongr)
    (mul_pos hN hM).le
  unfold N M L at hs ⊢
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ lo+2*b by positivity)
  unfold lo at hr' hs ⊢
  linarith only [hr', hs]

theorem excess_low (hz : lo ≤ z) (hz' : z ≤ hi) (hv : 0 ≤ v) (hv' : v ≤ 45/100)
    (hb : 0 ≤ b) (hd : pade (4603/1000*v) ≤ d) :
    0 ≤ excess z v b ∧ xLow v b ≤ 2*(excess z v b*d) := by
  have h := (excess_bounds hz hz' hv hv' hb).1
  have hj := j_nonneg hv hv' hb
  have he := le_trans (by positivity : 0 ≤ 99/100*j v b) h
  have hp : 0 < pade (4603/1000*v) := pade_pos (by positivity) (by linarith)
  refine ⟨he, ?_⟩
  unfold xLow
  linarith only [mul_le_mul h hd hp.le he]

theorem alloc_bounds (hz : lo ≤ z) (hz' : z ≤ hi) (hv : 0 ≤ v) (hv' : v ≤ 45/100)
    (hb : 0 ≤ b) (he : pade (136/100*v) ≤ e) (he' : e ≤ 1)
    (hd : pade (4603/1000*v) ≤ d) (hd' : d ≤ 1) (hk : 0 ≤ k) :
    yLow v b+4*(k*v^2)*xLow v b ≤ z+2*alloc z v b e d (k*v^2) ∧
    base z b-alloc z v b e d (k*v^2) ≤ v*(loss v b-2*k*v*xLow v b) := by
  obtain ⟨hw,hw'⟩ := vac_bounds hz hz' hv'
  have hD := (excess_bounds hz hz' hv hv' hb).2
  obtain ⟨hpos,hx⟩ := excess_low hz hz' hv hv' hb hd
  have hw0 := vac_pos hz hv'
  have hx' := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 4*(k*v^2))
  unfold alloc
  constructor
  · have hp : 0 < pade (136/100*v) := pade_pos (by positivity) (by linarith)
    unfold yLow
    have hw₁ := mul_le_mul hw he hp.le hw0.le
    unfold lo at hw₁ hz ⊢
    linarith only [hz, hx, hx', hw₁]
  · have h₁ : vac z v*(1-e) ≤ hi/L v*(1-pade (136/100*v)) :=
      mul_le_mul hw' (by linarith) (by linarith) (hw0.le.trans hw')
    have h₂ : excess z v b*(1-d) ≤ j v b*(1-pade (4603/1000*v)) :=
      mul_le_mul hD (by linarith) (by linarith) (j_nonneg hv hv' hb)
    rw [dropRate_eq hv (by norm_num)] at h₁ h₂
    have hg := alpha_gain hz hz' hv hv' hb
    have heq : alpha z (1-v) b = excess z v b + vac z v := by unfold excess; ring
    unfold loss
    linarith only [h₁,h₂,hg,heq,hx']

theorem alloc_nonneg {K : ℝ} (hz : lo ≤ z) (hz' : z ≤ hi) (hv : 0 ≤ v) (hv' : v ≤ 45/100)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hd : 0 ≤ d) (hk : 0 ≤ K) :
    0 ≤ alloc z v b e d K := by
  have hw := vac_pos hz hv'
  have hj := j_nonneg hv hv' hb
  have hD := le_trans (by positivity : 0 ≤ 99/100*j v b) (excess_bounds hz hz' hv hv' hb).1
  unfold alloc
  positivity

theorem lift_endpoint (hz : lo ≤ z) (hz' : z ≤ hi) (hv : 0 ≤ v) (hv' : v ≤ 45/100)
    (hb : 0 ≤ b) (he : pade (136/100*v) ≤ e) (he' : e ≤ 1)
    (hd : pade (4603/1000*v) ≤ d) (hd' : d ≤ 1) (hk : 0 ≤ k) (hk' : k ≤ 1)
    (ha : 0 ≤ a) (hB : hi+2*a ≤ B) (hB' : B ≤ 10924/10000) (hq : 54/100 ≤ q)
    (ht : Box.Primary k B q v b) :
    f z a (alloc z v b e d (k*v^2)) - f z a (base z b) ≤
      v*(q*(2-v-k*v)-26/1000-penalty B (xLow v b)) := by
  have he0 := (pade_pos (by positivity) (by linarith)).le.trans he
  have hd0 := (pade_pos (by positivity) (by linarith)).le.trans hd
  have hz0 := lo_pos.trans_le hz
  have hF := alloc_nonneg hz hz' hv hv' hb he0 hd0 (K := k*v^2) (by positivity)
  obtain ⟨hb0,hb'⟩ := base_bounds hz hb
  have hbase := hb0.trans_le hb'
  have hx := x_nonneg hv hv' hb
  have hr := room_nonneg hx hB' hq hv hv' hk'
  obtain ⟨hY,hH⟩ := alloc_bounds hz hz' hv hv' hb he he' hd hd' hk
  rcases le_total (base z b) (alloc z v b e d (k*v^2)) with h | h
  · exact (sub_nonpos.mpr (f_anti hz0 ha hbase.le h)).trans (mul_nonneg hv hr)
  have hB0 : 0 < B := lt_of_lt_of_le (by have := hi_pos; positivity) hB
  have haB : z+2*a ≤ B := le_trans (add_le_add_left hz' _) hB
  have hlow : lo+2*((lo+b)/N b) ≤ z+2*base z b := by gcongr
  have hlow0 : 0 < lo+2*((lo+b)/N b) := add_pos lo_pos (by positivity)
  have hy0 := y_pos hv hv' hb
  rw [f_sub hz0 hF hbase.le, div_le_iff₀ (by positivity)]
  let r := q*(2-v-k*v)-26/1000-penalty B (xLow v b)
  calc
    _ ≤ B*(v*(loss v b-2*k*v*xLow v b)) :=
      mul_le_mul haB hH (sub_nonneg.mpr h) hB0.le
    _ = v*(B*(loss v b-2*k*v*xLow v b)) := by ring
    _ ≤ v*(r*((lo+2*((lo+b)/N b))*(yLow v b+4*(k*v^2)*xLow v b))) :=
      mul_le_mul_of_nonneg_left (primary_bound hv hv' hb ht) hv
    _ ≤ _ := by
      rw [← mul_assoc v, mul_comm (z+2*alloc _ _ _ _ _ _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hlow hY (by positivity) (by positivity)) (mul_nonneg hv hr)

/-- The affine correction in K is valid on the full interval, including v = 0. -/
theorem lift_interval {K : ℝ} (hz : lo ≤ z) (hz' : z ≤ hi) (hv : 0 ≤ v)
    (hv' : v ≤ 45/100) (hb : 0 ≤ b) (he : pade (136/100*v) ≤ e) (he' : e ≤ 1)
    (hd : pade (4603/1000*v) ≤ d) (hd' : d ≤ 1) (hK : 0 ≤ K) (hK' : K ≤ v^2)
    (ha : 0 ≤ a) (hB : hi+2*a ≤ B) (hB' : B ≤ 10924/10000) (hq : 54/100 ≤ q)
    (h₀ : Box.Primary 0 B q v b) (h₁ : Box.Primary 1 B q v b) :
    f z a (alloc z v b e d K) - f z a (base z b) + 26/1000*v + penalty B (xLow v b)*v ≤
      q*((2-v)*v-K) := by
  have h (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1) :=
    lift_endpoint hz hz' hv hv' hb he he' hd hd' hk hk' ha hB hB' hq
  have he0 := (pade_pos (by positivity) (by linarith)).le.trans he
  have hd0 := (pade_pos (by positivity) (by linarith)).le.trans hd
  have hpos := (excess_low hz hz' hv hv' hb hd).1
  have hA := alloc_nonneg hz hz' hv hv' hb he0 hd0 (le_refl 0)
  let C := f z a (base z b) + v*(q*(2-v)-26/1000-penalty B (xLow v b))
  have aff (w : ℝ) : alloc z v b e d 0 + 4*(excess z v b*d)*w = alloc z v b e d w :=
    by unfold alloc; ring
  have hmain : f z a (alloc z v b e d K) ≤ C-q*K := by
    rw [← aff]
    apply interpolate (lo_pos.trans_le hz) (by linarith : 0 ≤ q) hA (by positivity) hK hK'
    · have h0 := h 0 le_rfl zero_le_one h₀
      rw [zero_mul] at h0
      unfold C
      linarith only [h0]
    · have h1 := h 1 zero_le_one le_rfl h₁
      rw [one_mul] at h1
      rw [aff]
      unfold C
      linarith only [h1]
  unfold C at hmain
  linarith only [hmain]

end Weight.FreeScalar
