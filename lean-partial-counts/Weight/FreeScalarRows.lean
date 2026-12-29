import Weight.FreeScalarUnit

/-! # Rational price bounds, including the continuous zero-mass value -/

noncomputable section
namespace Weight.FreeScalar
open Box

def logUpper (x : ℝ) := x*(x*x+21*x+30)/(9*x*x+36*x+30)
def kap (x : ℝ) := (1+x)*(x*x+21*x+30)/(9*x*x+36*x+30)

def coarse (u b : ℝ) :=
  (lo+u)*(u*u+21*u*lo+30*lo*lo) /
    (lo*(9*u*u+36*u*lo+30*lo*lo)*(lo+u+(2-u)*b))

variable {z u b l p a q X ε M A : ℝ}

theorem kap_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : kap x ≤ kap y := by
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le hxy
  unfold kap
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
  ring_nf
  positivity

theorem coarse_bound (hz : lo ≤ z) (hu : 0 ≤ u) (hu' : u ≤ 1) (hl : 0 ≤ l)
    (hb : l ≤ b) :
    (z+u)*logUpper (u/z) / (z+u+(2-u)*b) ≤ u*coarse u l := by
  have hlo := lo_pos
  have hz0 := hlo.trans_le hz
  have h2 : 0 < 2-u := by linarith
  have hb0 := hl.trans hb
  calc
    _ = u * kap (u/z) / (z+u+(2-u)*b) := by
      unfold logUpper kap
      field_simp
    _ ≤ u * kap (u/lo) / (lo+u+(2-u)*l) := by
      have hk := kap_mono (div_nonneg hu hz0.le) (div_le_div_of_nonneg_left hu hlo hz)
      have hk0 : 0 ≤ kap (u/lo) := by unfold kap; positivity
      have hk1 : 0 ≤ kap (u/z) := by unfold kap; positivity
      gcongr
    _ = _ := by
      unfold kap coarse
      field_simp

private theorem from_row {B r c m : ℝ} (hB : 0 < B) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hb : 0 ≤ b) (test : 0 ≤ row lo hi (37/100) B r c m u b) :
    coarse u b ≤ r+(c*(1-u)+m*((2-u)*((37/100-b)/(hi+2*b))))/B := by
  have := lo_pos
  have := hi_pos
  have h2 : 0 < 2-u := by linarith
  unfold coarse
  change 0 ≤ ((B*r+c*(1-u))*(hi+2*b)+m*(2-u)*(37/100-b)) *
    (lo*(9*u*u+36*u*lo+30*lo*lo)*(lo+u+(2-u)*b)) -
    (lo+u)*(u*u+21*u*lo+30*lo*lo)*B*(hi+2*b) at test
  unfold lo hi at test
  field_simp
  linarith only [test]

theorem coarse_floor (h : FloorCase l M A) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ l ∧ coarse u l ≤ M := by
  have hl : 0 ≤ l := by
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num
  have test : 0 ≤ row lo hi (37/100) 1 M 0 0 u l := by
    rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · exact of_floors floor21 hu hu'
    · exact of_floors floor540 hu hu'
    · exact of_floors floor290 hu hu'
    · exact of_floors floor210 hu hu'
  exact ⟨hl, by simpa using from_row one_pos hu hu' hl test⟩

theorem Child.truncate (hz : lo ≤ z) (hz' : z ≤ hi) (h : Child z p u b ε)
    (hu' : u ≤ 1) :
    21/1000 ≤ min b (37/100) ∧ min b (37/100) ≤ 37/100 ∧
    0 ≤ ε ∧ (2-u)*((37/100-min b (37/100))/(hi+2*min b (37/100))) ≤ ε := by
  obtain ⟨hb,hbp,hp,he⟩ := h
  have h0 := lo_pos.trans_le hz
  have hb0 : 0 ≤ b := by linarith
  have h2 : 0 ≤ 2-u := by linarith
  have he0 := (mul_nonneg h2 (f_nonneg h0 hb0 hbp)).trans he
  refine ⟨le_min hb (by norm_num), min_le_right _ _, he0, ?_⟩
  rcases le_total b (37/100) with h | h
  · rw [min_eq_left h]
    refine le_trans ?_ he
    unfold f
    have := sub_nonneg.mpr hbp
    have := sub_nonneg.mpr h
    gcongr
  · simpa [min_eq_right h]

theorem coarse_secondary (hz : lo ≤ z) (hz' : z ≤ hi) (h : Child z p u b ε)
    (hu : 0 ≤ u) (hu' : u ≤ 45/100) :
    coarse u (min b (37/100)) ≤ 136/100+95/100*ε := by
  have h1 : u ≤ 1 := by linarith
  obtain ⟨hl,hh,_,he⟩ := h.truncate hz hz' h1
  have t := of_rows secondary hu (by norm_num; linarith) hl hh
  have test : 0 ≤ row lo hi (37/100) 1 (136/100) 0 (95/100) u (min b (37/100)) := by
    norm_num at t ⊢
    exact t
  refine (from_row one_pos hu h1 (by linarith) test).trans ?_
  linarith only [he]

theorem coarse_diffuse (hz : lo ≤ z) (hz' : z ≤ hi) (budget : Budget a p q X)
    (ha : 0 ≤ a) (h : Child z p u b ε) (hu : 0 ≤ u) (hu' : u ≤ 55/100) :
    coarse u (min b (37/100)) ≤ X+8*z/(hi+2*a)*(4/10*ε+q*(1-u)) := by
  have h1 : u ≤ 1 := by linarith
  obtain ⟨hl,hh,he0,he⟩ := h.truncate hz hz' h1
  have hq : 0 ≤ q := by linarith [(budget_caps budget).2.2]
  have hx : ∃ B, hi+2*a ≤ B ∧
      0 ≤ row lo hi (37/100) B X (8*lo*q) (8*lo*(4/10)) u (min b (37/100)) := by
    rcases budget with ⟨ha',_,rfl,rfl⟩ | ⟨ha',_,rfl,rfl⟩
    · refine ⟨10924/10000, by unfold hi; linarith, ?_⟩
      have t := of_rows diffuseEarly hu (by norm_num; linarith) hl hh
      norm_num [lo] at t ⊢
      exact t
    · refine ⟨9684/10000, by unfold hi; linarith, ?_⟩
      have t := of_rows diffuseLate hu (by norm_num; linarith) hl hh
      norm_num [lo] at t ⊢
      exact t
  obtain ⟨B,hB,test⟩ := hx
  have hh0 := hi_pos
  have hl0 := lo_pos
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB
  refine (from_row hB0 hu h1 (by linarith) test).trans ?_
  have hcharge := sub_nonneg.mpr h1
  calc
    _ ≤ X+8*lo/B*(4/10*ε+q*(1-u)) := by
      rw [div_mul_eq_mul_div]
      gcongr
      linarith only [mul_le_mul_of_nonneg_left he hl0.le]
    _ ≤ _ := by gcongr

end Weight.FreeScalar
