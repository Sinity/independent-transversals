import Weight.Restore
import Weight.Cells
import Total.Main

/-!
# The total weight of the ring is the minimum up to `t = 9/2`
-/

section MainPart

/-!
## The total weight above the threshold

For `t ≤ 9/2` the total weight of every finite system with row masses `2` and loads at most `1` is at least
the total weight of the ring with the same number of rows.
-/

open Finset FreeLabel Set
open scoped Classical
namespace Weight
open Neutral

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {μ : (Σ r, L r) → ℝ}

/-- The activity as a function of `r`. -/
noncomputable def act (r : ℝ) : ℝ := r/(1-r)^2

theorem act_pos {r : ℝ} (hr : 0 < r) (h1 : r < 1) : 0 < act r :=
  div_pos hr (pow_pos (by linarith) 2)

theorem act_mono {r s : ℝ} (hr : 0 ≤ r) (h : r ≤ s) (h1 : s < 1) : act r ≤ act s := by
  have : 0 < 1-s := by linarith
  exact div_le_div₀ (hr.trans h) h (by positivity) (pow_le_pow_left₀ this.le (by linarith) 2)

theorem hasDerivAt_act {r : ℝ} (h1 : r < 1) : HasDerivAt act ((1+r)/(1-r)^3) r := by
  have h : (1-r) ≠ 0 := by linarith
  have := (hasDerivAt_id r).div (((hasDerivAt_id r).const_sub 1).pow 2) (pow_ne_zero 2 h)
  refine this.congr_deriv ?_
  simp only [id, Pi.pow_apply]
  field_simp
  ring

/-- Every activity has a parameter. -/
theorem exists_act {t : ℝ} (ht : 0 < t) : ∃ r, 0 < r ∧ r < 1 ∧ act r = t := by
  obtain ⟨hs, h, -, -⟩ := par_spec ht
  refine ⟨par t/(1+par t), by positivity, by rw [div_lt_one (by positivity)]; linarith, ?_⟩
  have : 1 - par t/(1+par t) = 1/(1+par t) := by field_simp; ring
  rw [act, this]
  field_simp
  linarith

/-- The logarithm of the quotient of the total weights. -/
noncomputable def ratio (G : SimpleGraph (Σ r, L r)) (μ : (Σ r, L r) → ℝ) (r : ℝ) : ℝ :=
  Real.log (Z G μ (act r)) - Real.log (ringZ (Fintype.card R) (act r))

theorem hasDerivAt_ratio [Nonempty R] (hG : IsSystem G μ) {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    HasDerivAt (ratio G μ) ((1+r)/(r*(1-r)) *
      ∑ i, (occupancy G μ (act r) i - ringOcc (Fintype.card R) (act r))) r := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n+1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  have ht := act_pos hr h1
  have hZ := Z_pos (G := G) hG.nonneg ht.le
  have hd := (((hasDerivAt_Z (G := G) hG.nonneg ht).log hZ.ne').sub (ring_log_deriv (n := n) ht)).comp r
    (hasDerivAt_act h1)
  rw [← hn] at hd
  refine hd.congr_deriv ?_
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have h : (1-r) ≠ 0 := by linarith
  have e : (1+r)/(r*(1-r)) = (1+r)/(1-r)^3/act r := by
    unfold act; field_simp
  rw [e]
  have := ht.ne'
  field_simp

theorem ratio_zero [Nonempty R] : ratio G μ 0 = 0 := by
  have h0 : ringZ (Fintype.card R) 0 = 1 := by
    have : 2 * Fintype.card R ≠ 0 := by have := Fintype.card_pos (α := R); omega
    unfold ringZ Neutral.root
    norm_num [this]
  simp [ratio, act, Z_zero, h0]

theorem continuousOn_ratio [Nonempty R] (hG : IsSystem G μ) : ContinuousOn (ratio G μ) (Set.Ico 0 1) := by
  have hcZ : Continuous (Z G μ) := by
    rw [show Z G μ = _ from funext Z_sum]
    fun_prop
  have hcr : Continuous (ringZ (Fintype.card R)) := by unfold ringZ Neutral.root; fun_prop
  intro r hr
  have ha : 0 ≤ act r := div_nonneg hr.1 (sq_nonneg _)
  have hc := (hasDerivAt_act hr.2).continuousAt
  exact (((hcZ.continuousAt.comp hc).log (Z_pos hG.nonneg ha).ne').sub
    ((hcr.continuousAt.comp hc).log (ringZ_pos ha).ne')).continuousWithinAt

/-- A polynomial lower bound for the gain in the derivative. -/
theorem gain_rate {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    r^2*(1 - 261/100*r + 3/2*r^2 - 31/100*r^3) ≤ (1-r^2)/r^2 *
      (both r / ((1/r - r + 2*del r 2)*(1/r - r + 2*del r 2 + 4*both r))) := by
  have hy : 0 ≤ 1 - 2*r := by linarith
  have ha : 0 < 1 - r^2 := by nlinarith
  have hd := del_pos hr 2
  have hg := both_nonneg hr h2
  have hd2 : del r 2 ≤ r^5 := by
    rw [del_two hr]
    exact div_le_self (by positivity) (by nlinarith [pow_pos hr 4, pow_pos hr 2])
  have hC : r*(1/r - r + 2*del r 2) = 1 - r^2 + 2*r*del r 2 := by field_simp
  have hB : 0 < 1/r - r + 2*del r 2 := by
    have : 0 < r*(1/r - r + 2*del r 2) := by rw [hC]; positivity
    exact pos_of_mul_pos_right this hr.le
  set B := 1/r - r + 2*del r 2
  set b := 1 - r^2 + 2*r^6 with hb
  have hb0 : 0 < b := by positivity
  have hBb : r*B ≤ b := by
    rw [hC]
    have := mul_le_mul_of_nonneg_left hd2 (show 0 ≤ 2*r by linarith)
    linarith
  have key : (1-r^2)*both r - r^2*(1 - 261/100*r + 3/2*r^2 - 31/100*r^3)*(b*(b + 4*r*both r)) =
      r^2*(11/25*(r^1*(1-2*r)^19) + 404/25*(r^2*(1-2*r)^18) + 6601/25*(r^3*(1-2*r)^17) + 64258/25*(r^4*(1-2*r)^16) + 83707/5*(r^5*(1-2*r)^15) + 1933588/25*(r^6*(1-2*r)^14) + 1306903/5*(r^7*(1-2*r)^13) + 16403053/25*(r^8*(1-2*r)^12) + 30864704/25*(r^9*(1-2*r)^11) + 8918981/5*(r^10*(1-2*r)^10) + 54709033/25*(r^11*(1-2*r)^9) + 72024067/25*(r^12*(1-2*r)^8) + 112273107/25*(r^13*(1-2*r)^7) + 164011473/25*(r^14*(1-2*r)^6) + 183287504/25*(r^15*(1-2*r)^5) + 143901986/25*(r^16*(1-2*r)^4) + 74926146/25*(r^17*(1-2*r)^3) + 4731542/5*(r^18*(1-2*r)^2) + 148736*(r^19*(1-2*r)^1) + 5908*(r^20*(1-2*r)^0)) / (4*(1+r)*(1+r^2)^2) := by
    have hn : 1-r^2 ≠ 0 := ha.ne'
    have h1 : (1+r) ≠ 0 := by positivity
    have h3 : (1-r) ≠ 0 := by linarith
    have e : both r = r^2*((1-2*r)*(2-r)*(1+r)*(1+r^2)^2 + (2*(1+r)*(1-r)^2-r))/(4*(1+r)*(1+r^2)^2) := by
      unfold both gain gain2
      rw [show 1-r^2 = (1-r)*(1+r) by ring]
      field_simp
      ring
    rw [e, hb]
    field_simp
    ring
  have k0 : 0 ≤ (1-r^2)*both r - r^2*(1 - 261/100*r + 3/2*r^2 - 31/100*r^3)*(b*(b + 4*r*both r)) := by
    rw [key]; positivity
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  by_cases hP : 0 ≤ r^2*(1 - 261/100*r + 3/2*r^2 - 31/100*r^3)
  · have m1 : (r*B)*(r*B + 4*r*both r) ≤ b*(b + 4*r*both r) :=
      mul_le_mul hBb (by linarith) (by positivity) hb0.le
    have := mul_le_mul_of_nonneg_left m1 hP
    linarith
  · push Not at hP
    have : 0 < r^2*(B*(B + 4*both r)) := by positivity
    exact (mul_nonpos_of_nonpos_of_nonneg hP.le this.le).trans (mul_nonneg ha.le hg)

/-- The gain up to `r = 1/2`. -/
theorem ratio_gain [Nonempty R] (hG : IsSystem G μ) (hR : 3 ≤ Fintype.card R) :
    MonotoneOn (fun r => ratio G μ r - (r^3/3 - 261/400*r^4 + 3/10*r^5 - 31/600*r^6) * defect G μ) (Set.Icc 0 (1/2)) := by
  have hS := defect_nonneg (isSystem_partial hG)
  have hp (r : ℝ) : HasDerivAt (fun r => (r^3/3 - 261/400*r^4 + 3/10*r^5 - 31/600*r^6) * defect G μ)
      (r^2*(1 - 261/100*r + 3/2*r^2 - 31/100*r^3) * defect G μ) r := by
    have := ((((((hasDerivAt_pow 3 r).div_const 3).sub ((hasDerivAt_pow 4 r).const_mul (261/400))).add
      ((hasDerivAt_pow 5 r).const_mul (3/10))).sub ((hasDerivAt_pow 6 r).const_mul (31/600)))).mul_const
        (defect G μ)
    refine this.congr_deriv ?_
    push_cast; ring
  have hd {r : ℝ} (hr : r ∈ interior (Set.Icc (0:ℝ) (1/2))) :
      HasDerivAt (fun r => ratio G μ r - (r^3/3 - 261/400*r^4 + 3/10*r^5 - 31/600*r^6) * defect G μ)
        ((1+r)/(r*(1-r)) * ∑ i, (occupancy G μ (act r) i - ringOcc (Fintype.card R) (act r)) -
          r^2*(1 - 261/100*r + 3/2*r^2 - 31/100*r^3) * defect G μ) r := by
    rw [interior_Icc] at hr
    exact (hasDerivAt_ratio hG hr.1 (by linarith [hr.2])).sub (hp r)
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ (fun r hr =>
    (hd hr).differentiableAt.differentiableWithinAt) fun r hr => ?_
  · have hc : ContinuousOn (fun r : ℝ => (r^3/3 - 261/400*r^4 + 3/10*r^5 - 31/600*r^6) * defect G μ) (Set.Icc 0 (1/2)) := by
      generalize defect G μ = S; fun_prop
    refine ((continuousOn_ratio hG).mono fun r (hr : r ∈ Set.Icc (0:ℝ) (1/2)) => ?_).sub hc
    exact ⟨hr.1, by linarith [hr.2]⟩
  · rw [(hd hr).deriv, sub_nonneg]
    rw [interior_Icc] at hr
    obtain ⟨h0, h2⟩ := hr
    have h1 : r < 1 := by linarith
    have a := occ_gain h0 h2.le hG hR (t := act r) rfl
    have c := mul_le_mul_of_nonneg_left a (show 0 ≤ (1+r)/(r*(1-r)) from
      div_nonneg (by linarith) (mul_nonneg h0.le (by linarith)))
    refine le_trans (mul_le_mul_of_nonneg_right (gain_rate h0 h2.le) hS) (le_trans (le_of_eq ?_) c)
    have e : (1+r)/(r*(1-r)) * (1/act r) = (1-r^2)/r^2 := by
      have : (1-r) ≠ 0 := by linarith
      unfold act; field_simp; ring
    rw [← e]; ring

/-- The loss on one interval. -/
theorem ratio_loss [Nonempty R] (hG : IsSystem G μ) (hR : 3 ≤ Fintype.card R)
    {lo hi v b M h γ c : ℝ} {d κ U T K q V : ℕ → ℝ} (C : Cell lo hi v b M h γ d κ U T K q V)
    (hc : M*v ≤ c*lo) :
    MonotoneOn (fun r => ratio G μ r + c * defect G μ * r) (Set.Icc lo hi) := by
  have hS := defect_nonneg (isSystem_partial hG)
  have hl := C.base.lo_ge
  have hu := C.base.hi_le
  have hMv : 0 ≤ M*v := mul_nonneg C.base.M_pos.le C.v_nonneg
  have hd {r : ℝ} (hr : r ∈ interior (Set.Icc lo hi)) :
      HasDerivAt (fun r => ratio G μ r + c * defect G μ * r)
        ((1+r)/(r*(1-r)) * ∑ i, (occupancy G μ (act r) i - ringOcc (Fintype.card R) (act r)) +
          c * defect G μ * 1) r := by
    rw [interior_Icc] at hr
    exact (hasDerivAt_ratio hG (by linarith [hr.1]) (by linarith [hr.2])).add
      ((hasDerivAt_id r).const_mul (c * defect G μ))
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ (fun r hr =>
    (hd hr).differentiableAt.differentiableWithinAt) fun r hr => ?_
  · have hc : ContinuousOn (fun r : ℝ => c * defect G μ * r) (Set.Icc lo hi) := by
      generalize defect G μ = S; fun_prop
    refine ((continuousOn_ratio hG).mono fun r (hr : r ∈ Set.Icc lo hi) => ?_).add hc
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · rw [(hd hr).deriv]
    rw [interior_Icc] at hr
    have h0 : 0 < r := by linarith [hr.1]
    have h1 : 0 < 1-r := by linarith [hr.2]
    have a := C.loss hr.1.le hr.2.le hG hR (t := act r) rfl
    have k := mul_le_mul_of_nonneg_left a (show 0 ≤ (1+r)/(r*(1-r)) by positivity)
    have e : (1+r)/(r*(1-r)) * -(1/act r * (M/(1/r-r)) * (v * defect G μ)) =
        -(M*v/r * defect G μ) := by
      have : 1-r^2 ≠ 0 := by nlinarith
      unfold act; field_simp; ring
    have g : M*v/r ≤ c := by
      rw [div_le_iff₀ h0]
      have : 0 ≤ c := by
        by_contra h'
        push Not at h'
        nlinarith
      exact hc.trans (mul_le_mul_of_nonneg_left hr.1.le this)
    have := mul_le_mul_of_nonneg_right g hS
    rw [e] at k
    linarith

/-- The parameter `569/1000` lies below the threshold. -/
theorem below_start : Below (act (569/1000)) := by
  have ht : 0 < act (569/1000) := act_pos (by norm_num) (by norm_num)
  have hp : par (act (569/1000)) = 569/431 := by
    unfold par
    have : 1 + 4*act (569/1000) = (1569/431)^2 := by unfold act; norm_num
    rw [this, Real.sqrt_sq (by norm_num)]; norm_num
  rw [below_iff ht, hp, Real.le_log_iff_exp_le (by norm_num)]
  have := exp_two_le (x := rate (569/431)/2) (by unfold rate; norm_num) (by unfold rate; norm_num)
  rw [mul_div_cancel₀ _ two_ne_zero] at this
  refine this.trans ?_
  unfold rate
  norm_num

theorem ratio_middle [Nonempty R] (hG : IsSystem G μ) :
    MonotoneOn (ratio G μ) (Set.Icc 0 (569/1000)) := by
  intro r hr s hs h
  have hs1 : s < 1 := by linarith [hs.2]
  have mem {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (569/1000)) : act x ∈ Set.Icc 0 (act (569/1000)) :=
    ⟨div_nonneg hx.1 (sq_nonneg _), act_mono hx.1 hx.2 (by norm_num)⟩
  exact ringRatio_mono hG below_start (mem hr) (mem hs) (act_mono hr.1 h hs1)

/-- The total loss from `r = 1/2` on. -/
theorem ratio_half [Nonempty R] (hG : IsSystem G μ) (hR : 3 ≤ Fintype.card R) {r : ℝ} (hr : 1/2 ≤ r)
    (hr1 : r ≤ 1567/2500) :
    ratio G μ (1/2) ≤ ratio G μ r + (121/12800 - 1/1000) * defect G μ := by
  have hS := defect_nonneg (isSystem_partial hG)
  set S := defect G μ
  have m {x y : ℝ} (hx : 1/2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 569/1000) : ratio G μ x ≤ ratio G μ y :=
    ratio_middle hG ⟨by linarith, by linarith⟩ ⟨by linarith, hy⟩ hxy
  have loss {lo hi v b M h γ c : ℝ} {d κ U T K q V : ℕ → ℝ} (C : Cell lo hi v b M h γ d κ U T K q V)
      (hc : M*v ≤ c*lo) {x : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
      ratio G μ lo ≤ ratio G μ x + c * S * (x - lo) := by
    have := ratio_loss hG hR C hc (left_mem_Icc.mpr C.lt) ⟨h1, h2⟩ h1
    simp only at this
    linarith
  rcases le_total r (569/1000) with h0 | h0
  · linarith [m le_rfl hr h0]
  have b0 := m le_rfl (by norm_num : (1:ℝ)/2 ≤ 569/1000) le_rfl
  -- one interval after the other
  rcases le_total r (287/500) with h1 | h1
  · have := loss cell1 (c := 313/6250) (by norm_num) h0 h1
    have := mul_le_mul_of_nonneg_left (show r - 569/1000 ≤ 287/500 - 569/1000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 313/6250 by norm_num) hS)
    linarith
  have b1 := loss cell1 (c := 313/6250) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (5789/10000) with h2 | h2
  · have := loss cell2 (c := 5803/100000) (by norm_num) h1 h2
    have := mul_le_mul_of_nonneg_left (show r - 287/500 ≤ 5789/10000 - 287/500 by linarith) (mul_nonneg (show (0:ℝ) ≤ 5803/100000 by norm_num) hS)
    linarith
  have b2 := loss cell2 (c := 5803/100000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (1459/2500) with h3 | h3
  · have := loss cell3 (c := 6579/100000) (by norm_num) h2 h3
    have := mul_le_mul_of_nonneg_left (show r - 5789/10000 ≤ 1459/2500 - 5789/10000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 6579/100000 by norm_num) hS)
    linarith
  have b3 := loss cell3 (c := 6579/100000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (2941/5000) with h4 | h4
  · have := loss cell4 (c := 7369/100000) (by norm_num) h3 h4
    have := mul_le_mul_of_nonneg_left (show r - 1459/2500 ≤ 2941/5000 - 1459/2500 by linarith) (mul_nonneg (show (0:ℝ) ≤ 7369/100000 by norm_num) hS)
    linarith
  have b4 := loss cell4 (c := 7369/100000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (2963/5000) with h5 | h5
  · have := loss cell5 (c := 8139/100000) (by norm_num) h4 h5
    have := mul_le_mul_of_nonneg_left (show r - 2941/5000 ≤ 2963/5000 - 2941/5000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 8139/100000 by norm_num) hS)
    linarith
  have b5 := loss cell5 (c := 8139/100000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (5969/10000) with h6 | h6
  · have := loss cell6 (c := 1807/20000) (by norm_num) h5 h6
    have := mul_le_mul_of_nonneg_left (show r - 2963/5000 ≤ 5969/10000 - 2963/5000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 1807/20000 by norm_num) hS)
    linarith
  have b6 := loss cell6 (c := 1807/20000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (601/1000) with h7 | h7
  · have := loss cell7 (c := 5329/50000) (by norm_num) h6 h7
    have := mul_le_mul_of_nonneg_left (show r - 5969/10000 ≤ 601/1000 - 5969/10000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 5329/50000 by norm_num) hS)
    linarith
  have b7 := loss cell7 (c := 5329/50000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (6049/10000) with h8 | h8
  · have := loss cell8 (c := 2503/20000) (by norm_num) h7 h8
    have := mul_le_mul_of_nonneg_left (show r - 601/1000 ≤ 6049/10000 - 601/1000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 2503/20000 by norm_num) hS)
    linarith
  have b8 := loss cell8 (c := 2503/20000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (3043/5000) with h9 | h9
  · have := loss cell9 (c := 7333/50000) (by norm_num) h8 h9
    have := mul_le_mul_of_nonneg_left (show r - 6049/10000 ≤ 3043/5000 - 6049/10000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 7333/50000 by norm_num) hS)
    linarith
  have b9 := loss cell9 (c := 7333/50000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (3061/5000) with h10 | h10
  · have := loss cell10 (c := 17289/100000) (by norm_num) h9 h10
    have := mul_le_mul_of_nonneg_left (show r - 3043/5000 ≤ 3061/5000 - 3043/5000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 17289/100000 by norm_num) hS)
    linarith
  have b10 := loss cell10 (c := 17289/100000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (1231/2000) with h11 | h11
  · have := loss cell11 (c := 4061/20000) (by norm_num) h10 h11
    have := mul_le_mul_of_nonneg_left (show r - 3061/5000 ≤ 1231/2000 - 3061/5000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 4061/20000 by norm_num) hS)
    linarith
  have b11 := loss cell11 (c := 4061/20000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (1237/2000) with h12 | h12
  · have := loss cell12 (c := 5963/25000) (by norm_num) h11 h12
    have := mul_le_mul_of_nonneg_left (show r - 1231/2000 ≤ 1237/2000 - 1231/2000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 5963/25000 by norm_num) hS)
    linarith
  have b12 := loss cell12 (c := 5963/25000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (6213/10000) with h13 | h13
  · have := loss cell13 (c := 28423/100000) (by norm_num) h12 h13
    have := mul_le_mul_of_nonneg_left (show r - 1237/2000 ≤ 6213/10000 - 1237/2000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 28423/100000 by norm_num) hS)
    linarith
  have b13 := loss cell13 (c := 28423/100000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (6237/10000) with h14 | h14
  · have := loss cell14 (c := 34247/100000) (by norm_num) h13 h14
    have := mul_le_mul_of_nonneg_left (show r - 6213/10000 ≤ 6237/10000 - 6213/10000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 34247/100000 by norm_num) hS)
    linarith
  have b14 := loss cell14 (c := 34247/100000) (by norm_num) (by norm_num) le_rfl
  rcases le_total r (391/625) with h15 | h15
  · have := loss cell15 (c := 10381/25000) (by norm_num) h14 h15
    have := mul_le_mul_of_nonneg_left (show r - 6237/10000 ≤ 391/625 - 6237/10000 by linarith) (mul_nonneg (show (0:ℝ) ≤ 10381/25000 by norm_num) hS)
    linarith
  have b15 := loss cell15 (c := 10381/25000) (by norm_num) (by norm_num) le_rfl
  have := loss cell16 (c := 24511/50000) (by norm_num) h15 hr1
  have := mul_le_mul_of_nonneg_left (show r - 391/625 ≤ 1567/2500 - 391/625 by linarith) (mul_nonneg (show (0:ℝ) ≤ 24511/50000 by norm_num) hS)
  linarith

/-- **Quantitative form.** For `2 ≤ t ≤ 9/2` the logarithm exceeds a multiple of the defect. -/
theorem ratio_ge [Nonempty R] (hG : IsSystem G μ) (hR : 3 ≤ Fintype.card R) {r : ℝ} (hr : 1/2 ≤ r)
    (hr1 : r ≤ 1567/2500) : defect G μ/1000 ≤ ratio G μ r := by
  have g := ratio_gain hG hR (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (by norm_num : (0:ℝ) ≤ 1/2)
  simp only [ratio_zero] at g
  norm_num at g
  have := ratio_half hG hR hr hr1
  linarith

/-- One or two rows, for every activity. -/
theorem small [Nonempty R] (hG : IsSystem G μ) (hR : Fintype.card R ≤ 2) {t : ℝ} (ht : 0 < t) :
    ringZ (Fintype.card R) t ≤ Z G μ t := by
  have hμ := isSystem_partial hG
  obtain ⟨-, h1, -, -⟩ := par_spec ht
  rw [Z_eq ht, ringZ, root_eq ht, add_sub_cancel_left]
  set p := par t
  have hp := Fintype.card_pos (α := R)
  rcases (show Fintype.card R = 1 ∨ Fintype.card R = 2 by omega) with h | h
  · obtain ⟨i, hi⟩ := card_eq_one.mp (card_univ.trans h)
    rw [h, hi, count_single, show mass μ i = 2 from hG.rows i]
    have : t^1*(1/t + 2) = 1 + 2*t := by field_simp
    rw [this, ← h1]
    exact le_of_eq (by ring)
  · obtain ⟨i, k, hik, hi⟩ := card_eq_two.mp (card_univ.trans h)
    have e1 : ({i, k} : Finset R).erase i = {k} := by
      rw [Finset.erase_insert]
      simpa using hik
    have c1 : (1/t+2)^2 - 2 ≤ FreeLabel.count G μ (fun _ => 1/t) univ := by
      rw [hi, count_row (mem_insert_self i {k}), e1, count_single, show mass μ k = 2 from hG.rows k]
      have : ∑ a, μ ⟨i, a⟩ * (1/t + 1) ≤
          ∑ a, μ ⟨i, a⟩ * FreeLabel.count G (off (nbr G ⟨i, a⟩) μ) (fun _ => 1/t) {k} := by
        refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hμ.nonneg _)
        rw [count_single, mass_off, show mass μ k = 2 from hG.rows k]
        have := load_part_le hμ {k} ⟨i, a⟩
        rw [sum_singleton] at this
        linarith
      rw [← sum_mul, show ∑ a, μ ⟨i, a⟩ = 2 from hG.rows i] at this
      linarith
    rw [h]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left c1 (by positivity))
    have : t^2*((1/t+2)^2 - 2) = (1+2*t)^2 - 2*t^2 := by field_simp
    rw [this, ← h1]
    ring

/-- The logarithm of the quotient is nonnegative. -/
theorem ratio_nonneg [Nonempty R] (hG : IsSystem G μ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1567/2500) :
    0 ≤ ratio G μ r := by
  rw [← ratio_zero (G := G) (μ := μ)]
  rcases Nat.lt_or_ge (Fintype.card R) 3 with h | h
  · rw [ratio_zero]
    rcases hr.eq_or_lt with rfl | h0
    · rw [ratio_zero]
    have ha := act_pos h0 (by linarith)
    exact sub_nonneg.mpr (Real.log_le_log (ringZ_pos ha.le) (small hG (by omega) ha))
  rcases le_total r (1/2) with h2 | h2
  · exact ratio_middle hG ⟨le_rfl, by norm_num⟩ ⟨hr, by linarith⟩ hr
  · rw [ratio_zero]
    have := ratio_ge hG h h2 hr1
    have := defect_nonneg (isSystem_partial hG)
    linarith

theorem act_range {t : ℝ} (ht : 0 < t) (h : t ≤ 9/2) :
    ∃ r, 0 < r ∧ r ≤ 1567/2500 ∧ act r = t := by
  obtain ⟨r, h0, h1, rfl⟩ := exists_act ht
  refine ⟨r, h0, ?_, rfl⟩
  by_contra h'
  push Not at h'
  have := act_mono (by norm_num) h'.le h1
  have : (9/2 : ℝ) < act (1567/2500) := by unfold act; norm_num
  linarith

/-- **The total weight.** For `t ≤ 9/2` it is at least that of the ring with the same number of rows. -/
theorem ringZ_le_Z [Nonempty R] (hG : IsSystem G μ) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 9/2) :
    ringZ (Fintype.card R) t ≤ Z G μ t := by
  rcases ht.eq_or_lt with rfl | h0
  · have h0 : ringZ (Fintype.card R) 0 = 1 := by
      have : 2 * Fintype.card R ≠ 0 := by have := Fintype.card_pos (α := R); omega
      unfold ringZ Neutral.root
      norm_num [this]
    rw [Z_zero, h0]
  obtain ⟨r, r0, r1, rfl⟩ := act_range h0 h
  have := ratio_nonneg hG r0.le r1
  rw [ratio, sub_nonneg] at this
  exact (Real.log_le_log_iff (ringZ_pos ht) (Z_pos hG.nonneg ht)).mp this

/-- **Stability.** For `2 ≤ t ≤ 9/2` and at least three rows the total weight exceeds that of the ring by a
factor that is exponential in the defect. -/
theorem ringZ_mul_exp_le [Nonempty R] (hG : IsSystem G μ) (hR : 3 ≤ Fintype.card R) {t : ℝ} (ht : 2 ≤ t)
    (h : t ≤ 9/2) : ringZ (Fintype.card R) t * Real.exp (defect G μ/1000) ≤ Z G μ t := by
  obtain ⟨r, r0, r1, rfl⟩ := act_range (by linarith) h
  have h2 : 1/2 ≤ r := by
    by_contra h'
    push Not at h'
    have h3 : 0 < 1-r := by linarith
    rw [act, le_div_iff₀ (by positivity)] at ht
    nlinarith
  have := ratio_ge hG hR h2 r1
  have t0 : 0 ≤ act r := by linarith
  rw [ratio] at this
  rw [← Real.log_le_log_iff (mul_pos (ringZ_pos t0) (Real.exp_pos _)) (Z_pos hG.nonneg t0),
    Real.log_mul (ringZ_pos t0).ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith

end Weight

end MainPart

section EqualityPart

/-!
## The case of equality, and the statements in the published definitions
-/

open Finset FreeLabel
open scoped Classical
namespace Weight
open Neutral

section
variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {μ : (Σ r, L r) → ℝ}

theorem half_le {r : ℝ} (h1 : r < 1) (h : 2 ≤ act r) : 1/2 ≤ r := by
  by_contra h'
  push Not at h'
  have h3 : 0 < 1-r := by linarith
  rw [act, le_div_iff₀ (by positivity)] at h
  nlinarith

/-- Equality at one activity in `[2, 9/2]` gives equality at the activity `2`. -/
theorem eq_at_two [Nonempty R] (hG : IsSystem G μ) (hR : 3 ≤ Fintype.card R) {t : ℝ} (ht : 2 ≤ t)
    (h : t ≤ 9/2) (e : Z G μ t = ringZ (Fintype.card R) t) : Z G μ 2 = ringZ (Fintype.card R) 2 := by
  obtain ⟨r, r0, r1, rfl⟩ := act_range (by linarith) h
  have h2 := half_le (by linarith) ht
  have z : ratio G μ r = 0 := by rw [ratio, e, sub_self]
  have hS := defect_nonneg (isSystem_partial hG)
  have a := ratio_ge hG hR h2 r1
  have b := ratio_half hG hR h2 r1
  have c := ratio_nonneg hG (r := 1/2) (by norm_num) (by norm_num)
  rw [z] at a b
  have hS0 : defect G μ = 0 := by linarith
  rw [hS0] at b
  have d : ratio G μ (1/2) = 0 := by linarith
  have e2 : act (1/2) = 2 := by unfold act; norm_num
  rw [ratio, e2, sub_eq_zero] at d
  exact Real.log_injOn_pos (Z_pos hG.nonneg zero_le_two) (ringZ_pos zero_le_two) d
end

variable {R : Type} {L : R → Type} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m : (Σ r, L r) → ℝ}

/-- **The total weight.** Row masses `2`, loads at most `1`, and `0 ≤ t ≤ 9/2`. -/
theorem total_ring_le [Nonempty R] (hG : IsSystem G m) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 9/2) :
    let ρ := (1 + √(1 + 4 * t)) / 2
    ρ ^ (2 * Fintype.card R) + (ρ - 1) ^ (2 * Fintype.card R) ≤
      ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x :=
  ringZ_le_Z hG ht h

/-- **Equality.** For at least three rows and `0 < t ≤ 9/2` equality holds exactly for the ring. -/
theorem total_ring_eq_iff (hG : IsSystem G m) (h3 : 3 ≤ Fintype.card R) {t : ℝ} (ht : 0 < t)
    (h : t ≤ 9/2) :
    let ρ := (1 + √(1 + 4 * t)) / 2
    ∑ x with IsChoice G univ x, weight (fun v ↦ t * m v) (fun _ ↦ 1) univ x =
        ρ ^ (2 * Fintype.card R) + (ρ - 1) ^ (2 * Fintype.card R) ↔
      ∃ r : ZMod (Fintype.card R) → R, Function.Bijective r ∧ IsRing G m r := by
  intro ρ
  have : NeZero (Fintype.card R) := ⟨by omega⟩
  have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro e
    rcases le_total t 2 with h2 | h2
    · exact (Total.total_ring_eq_iff hG h3 ht (Total.below_of_le_three ht (by linarith))).mp e
    · exact (Total.total_ring_eq_iff hG h3 two_pos below_two).mp (eq_at_two hG h3 h2 h e)
  · intro hr
    have h1 := (Total.ringLike_iff hG (by omega) (Fintype.equivFin R)).mpr hr
    rw [Total.total_eq (Total.same_sys hG (Fintype.equivFin R)) t, h1.Q_eq ht.le, Ring.ringQ,
      show ρ - 1 = (√(1 + 4 * t) - 1) / 2 by simp only [ρ]; ring]

/-- **Graphs.** Rows of `2 d` vertices and at most `d` neighbours in the other rows. The partial independent
transversals with weights `(t / d) ^ size` have at least the total weight of the ring. -/
theorem graph_ring_le [Nonempty R] {d : ℕ} (hd : 0 < d) (G : SimpleGraph (Σ r, L r))
    (rows : ∀ r, Fintype.card (L r) = 2 * d)
    (degree : ∀ v : Σ r, L r, #{u | u.1 ≠ v.1 ∧ G.Adj v u} ≤ d) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 9/2) :
    let ρ := (1 + √(1 + 4 * t)) / 2
    ρ ^ (2 * Fintype.card R) + (ρ - 1) ^ (2 * Fintype.card R) ≤
      ∑ x with IsChoice G univ x, (t / d) ^ #{r | x r ≠ none} := by
  intro ρ
  refine (total_ring_le (CheckFree.isSystem_of_graph hd G rows degree) ht h).trans_eq
    (sum_congr rfl fun x _ ↦ ?_)
  rw [weight, ← prod_const, prod_filter]
  refine prod_congr rfl fun r _ ↦ ?_
  cases x r with
  | none => simp
  | some a => simp [div_eq_mul_inv]

end Weight

end EqualityPart
