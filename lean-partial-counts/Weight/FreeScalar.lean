import Weight.FreeScalarAnalytic
import Weight.FreeScalarFloors

/-!
# Scalar comparisons after freeing the marked choices

The price is per row, including the factor u. Thus the statements include
zero buckets without division or a special value for the logarithmic ratio.
The only input about the choice distribution in each terminal comparison
is a lower bound for A. All parameters, including K and E, are real.
-/

noncomputable section
namespace Weight.FreeScalar
open Real

def price (z u b : ℝ) := (z+u)*log (1+u/z) / (z+u+(2-u)*b)

variable {z : ℝ}

private theorem price_le (hz : lo ≤ z) {u b l r : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hl : 0 ≤ l) (hb : l ≤ b) (hr : coarse u l ≤ r) : price z u b ≤ u*r := by
  have hz0 := lo_pos.trans_le hz
  have hb0 := hl.trans hb
  have h2 : 0 < 2-u := by linarith
  refine le_trans ?_ ((coarse_bound hz hu hu' hl hb).trans (mul_le_mul_of_nonneg_left hr hu))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_upper (div_nonneg hu hz0.le)) (by positivity)) (by positivity)

/-- Use with exp_floor for one induction step. -/
theorem price_floor (hz : lo ≤ z) (_hz' : z ≤ hi) {l M h u b : ℝ}
    (hc : FloorCase l M h) (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : l ≤ b) : price z u b ≤ u*M := by
  obtain ⟨hl,hr⟩ := coarse_floor hc hu hu'
  exact price_le hz hu hu' hl hb hr

theorem log_saving (hz : lo ≤ z) (_hz' : z ≤ hi) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 45/100) :
    log (1+u/z) ≤ 4603/1000*u - 4*u^2 := by
  have hz0 := lo_pos.trans_le hz
  have ht : u/z ≤ 4603/1000*u := by
    rw [div_le_iff₀ hz0]
    unfold lo at hz
    linarith only [hu, mul_le_mul_of_nonneg_left hz hu]
  refine le_trans (log_le_log (by positivity) (by gcongr : 1+u/z ≤ 1+4603/1000*u)) ?_
  exact (log_upper (by positivity)).trans (logUpper_saving hu hu')

theorem price_secondary (hz : lo ≤ z) (hz' : z ≤ hi) {p u b ε : ℝ}
    (hc : Child z p u b ε) (hu : 0 ≤ u) (hu' : u ≤ 45/100) :
    price z u b ≤ u*(136/100+95/100*ε) :=
  price_le hz hu (by linarith) (le_min (by linarith [hc.1]) (by norm_num))
    (min_le_left _ _) (coarse_secondary hz hz' hc hu hu')

/-- Diffuse single-row estimate, including u = 0. -/
theorem price_diffuse (hz : lo ≤ z) (hz' : z ≤ hi) {a p q X u b ε : ℝ}
    (h : Budget a p q X) (ha : 0 ≤ a) (hc : Child z p u b ε)
    (hu : 0 ≤ u) (hu' : u ≤ 55/100) :
    price z u b ≤ u*(X+8*z/(hi+2*a)*(4/10*ε+q*(1-u))) :=
  price_le hz hu (by linarith) (le_min (by linarith [hc.1]) (by norm_num))
    (min_le_left _ _) (coarse_diffuse hz hz' h ha hc hu hu')

/-- S is a total price, C the allowed charge. -/
theorem diffuse (hz : lo ≤ z) (hz' : z ≤ hi) {a p q X C S A : ℝ}
    (h : Budget a p q X) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hS : S ≤ X+8*z/(hi+2*a)*C) (hA : exp (-S) ≤ A) : f z a A ≤ C := by
  have hz0 := lo_pos.trans_le hz
  have := hi_pos
  let s := 8*z/(hi+2*a)*C
  have hs : 0 ≤ s := by unfold s; positivity
  have hw : exp (-X)*exp (-s) ≤ A := by
    rw [← exp_add, ← neg_add]
    exact (exp_le_exp.mpr (neg_le_neg hS)).trans hA
  have hd := log_slope hz0 ha (le_refl 0) (exp_pos (-X)).le (add_le_add_left hz' (2*a)) hs
  rw [zero_add, zero_add, show (hi+2*a)/(8*(z+2*0))*s = C from diffuse_cancel hz0 ha C] at hd
  have h0 : f z a (exp (-X)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (budget_exp h)) (by positivity)
  exact (f_anti hz0 ha (by positivity) hw).trans (hd.trans (by linarith only [h0]))

private theorem alloc_shift {v b K B a E : ℝ} (hz : lo ≤ z) (hz' : z ≤ hi)
    (hv : 0 ≤ v) (hv' : v ≤ 45/100) (hb : 0 ≤ b) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hB : hi+2*a ≤ B) (hE : 0 ≤ E) (hE' : E ≤ 2*(137/100)*v) :
    f z a (alloc z v b (exp (-(136/100*v+95/100*E))) (exp (-(4603/1000*v))) K) ≤
      f z a (alloc z v b (exp (-(136/100*v))) (exp (-(4603/1000*v))) K) +
        (4/10*E+penalty B (xLow v b)*v) := by
  have hz0 := lo_pos.trans_le hz
  let d := excess z v b*exp (-(4603/1000*v))*(1+4*K)
  let w := vac z v*exp (-(136/100*v))
  obtain ⟨hpos,hx⟩ := excess_low hz hz' hv hv' hb (pade_lower (by positivity))
  have hd : 0 ≤ d := by unfold d; positivity
  have hw : 0 ≤ w := mul_nonneg (vac_pos hz hv').le (exp_pos _).le
  have hs := log_slope hz0 ha hd hw ((add_le_add_left hz' (2*a)).trans hB)
    (by positivity : 0 ≤ 95/100*E)
  have hB0 : 0 ≤ B := le_trans (by have := hi_pos; positivity) hB
  have hxd : xLow v b ≤ 2*d := by
    apply hx.trans
    unfold d
    linarith only [mul_nonneg (mul_nonneg hpos (exp_pos (-(4603/1000*v))).le) hK]
  have hc := penalty_le hz hB0 (x_nonneg hv hv' hb) hxd hE hE'
  unfold alloc
  rw [neg_add, exp_add, ← mul_assoc, add_comm _ d, add_comm w d]
  exact hs.trans (add_le_add_right hc _)

/-- Dominant comparison including the secondary slope and unit propagation.
K may include the squares from absent rows. No divisions by 1-u or K. -/
theorem dominant (hz : lo ≤ z) (hz' : z ≤ hi) {a p q X u b ε K E A : ℝ}
    (h : Budget a p q X) (ha : 0 ≤ a) (hc : Child z p u b ε)
    (heq : a = 1-1/(1+z+p)) (hu : 55/100 ≤ u) (hu' : u ≤ 1)
    (hK : 0 ≤ K) (hK' : K ≤ (1-u)^2) (hE : 0 ≤ E) (hE' : E ≤ 2*(137/100)*(1-u))
    (hA : z/(z+u)*exp (-(136/100*(1-u)+95/100*E)) +
      (alpha z u b-z/(z+u))*exp (-(4603/1000*(1-u)))*(1+4*K) ≤ A) :
    f z a A ≤ 4/10*(u*ε+E)+q*(1-u^2-K) := by
  have hv := sub_nonneg.mpr hu'
  have hv' : 1-u ≤ 45/100 := by linarith
  obtain ⟨hb,hbp,hp,he⟩ := hc
  have hb0 : 0 ≤ b := by linarith
  obtain ⟨_,hp',hq⟩ := budget_caps h
  obtain ⟨B,hB,hB',h₀,h₁⟩ := primary_cases h hv hv' hb hbp
  have ht := unit_propagation hz hz' hp hp' hb0 hbp heq hu hu' he
  have hiK := lift_interval hz hz' hv hv' hb0 (pade_lower (by positivity))
    (exp_le_one_iff.mpr (by linarith)) (pade_lower (by positivity))
    (exp_le_one_iff.mpr (by linarith)) hK hK' ha hB hB' hq h₀ h₁
  have hs := alloc_shift hz hz' hv hv' hb0 hK ha hB hE hE'
  have hlow :
      alloc z (1-u) b (exp (-(136/100*(1-u)+95/100*E))) (exp (-(4603/1000*(1-u)))) K ≤ A := by
    simpa only [alloc, excess, vac, sub_sub_cancel] using hA
  have hm := f_anti (lo_pos.trans_le hz) ha
    (alloc_nonneg hz hz' hv hv' hb0 (exp_pos _).le (exp_pos _).le hK) hlow
  unfold base at hiK
  linarith only [hm,ht,hiK,hs]

end Weight.FreeScalar
