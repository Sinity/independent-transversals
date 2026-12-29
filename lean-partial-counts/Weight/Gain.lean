import Weight.Loss

/-!
# The gain up to `r = 1/2`
-/

section GainPart

/-!
## The gain for `r ≤ 1/2`

Labels with conflicts in two different rows are avoided with a probability above the value for the ring. This
gives a gain for the total weight, proportional to the split mass.
-/

open Finset Function FreeLabel NTCoeff
open scoped Classical
namespace Weight
open Neutral

/-- The gain for one label. -/
noncomputable def gain (r : ℝ) : ℝ := r^2*(1-2*r)*((2-r)/4)

/-- The quadratic coefficient, with its sign changed. -/
noncomputable def slack (r : ℝ) : ℝ :=
  -quad r ((1-r) + del r 2) (2 * ((1+r^2)/r * del r 2)) 0 (r/(1-r^2))

theorem slack_ge {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) :
    (1-2*r)*(1-r/2)*(1-r^2) ≤ slack r * (1-2*r^2) := by
  have hq : 0 < 1 + r^2 + r^4 := by positivity
  have ha : 0 < 1 - r^2 := by nlinarith
  have hy : 0 ≤ 1 - 2*r := by linarith
  have hb : 0 < 1 - 2*r^2 := by nlinarith
  have hL : r/(1-r^2) ≤ 2/3 := by rw [div_le_iff₀ ha]; nlinarith
  have hL0 : 0 < r/(1-r^2) := by positivity
  set L := r/(1-r^2) with hLd
  have hd := del_pos hr 2
  have t : L^3/60/(1-L/6) ≤ L^3*(3/160) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_pos hL0 3).le (sub_nonneg.mpr hL)]
  have low : (1-r)^2 - ((1-r)+del r 2)*r^2 - 2*(1+r^2)*del r 2 - (((1-r)+del r 2)*r^3 + (1-r)^3)*(L/3) -
      (((1-r)+del r 2)*r^5 + (1-r)^5)*(L^3*(3/160)) ≤ slack r := by
    have a1 : 0 ≤ ((1-r)+del r 2)*r^5 + (1-r)^5 := by
      have : 0 < 1-r := by linarith
      positivity
    have := mul_le_mul_of_nonneg_left t a1
    have e : r*(2 * ((1+r^2)/r * del r 2)) = 2*(1+r^2)*del r 2 := by field_simp
    unfold slack quad
    rw [e]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right low hb.le)
  rw [← sub_nonneg, del_two hr, hLd]
  have key : ((1-r)^2 - ((1-r)+r^5/(1+r^2+r^4))*r^2 - 2*(1+r^2)*(r^5/(1+r^2+r^4)) -
      (((1-r)+r^5/(1+r^2+r^4))*r^3 + (1-r)^3)*(r/(1-r^2)/3) -
      (((1-r)+r^5/(1+r^2+r^4))*r^5 + (1-r)^5)*((r/(1-r^2))^3*(3/160)))*(1-2*r^2) -
      (1-2*r)*(1-r/2)*(1-r^2) =
      (1/6*(r^1*(1-2*r)^14) + 11/3*(r^2*(1-2*r)^13) + 17351/480*(r^3*(1-2*r)^12) + 101269/480*(r^4*(1-2*r)^11) + 129991/160*(r^5*(1-2*r)^10) + 209569/96*(r^6*(1-2*r)^9) + 508681/120*(r^7*(1-2*r)^8) + 2937673/480*(r^8*(1-2*r)^7) + 203081/30*(r^9*(1-2*r)^6) + 356671/60*(r^10*(1-2*r)^5) + 130411/30*(r^11*(1-2*r)^4) + 339079/120*(r^12*(1-2*r)^3) + 24734/15*(r^13*(1-2*r)^2) + 7187/10*(r^14*(1-2*r)^1) + 768/5*(r^15*(1-2*r)^0)) / ((1+r^2+r^4)*(1-r^2)^3) := by
    have hqn := hq.ne'
    have han := ha.ne'
    generalize hE : 1 - r^2 = E at han
    generalize hF : 1 + r^2 + r^4 = F at hqn
    field_simp
    rw [← hE, ← hF]
    ring
  rw [key]
  positivity

theorem gain_nonneg {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) : 0 ≤ gain r := by
  unfold gain
  have : 0 ≤ 1-2*r := by linarith
  have : 0 < 2-r := by linarith
  positivity

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ r, Fintype (L r)]
  {G : SimpleGraph (Σ r, L r)} {m μ : (Σ r, L r) → ℝ}

set_option maxHeartbeats 1000000 in
/-- **Avoidance with the gain of split marks.** -/
theorem split_avoid {r : ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) {A : Finset R} {n : ℕ} (hA : #A = n+1)
    (hn1 : 1 ≤ n) (h : Partial G m) (S : Set (Σ r, L r)) (hS : ∑ k ∈ A, mark S m k ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ r/3) :
    ((1-r) + del r #A * room G m A + (del r #A + η) * (1 - ∑ i ∈ A, mark S m i) +
      gain r * pairs A (mark S m)) * FreeLabel.count G m (vac (r/(1-r)) m) A ≤
      FreeLabel.count G (off S m) (vac (r/(1-r)) m) A := by
  have h1 : r < 1 := by linarith
  have ha : 0 < 1 - r^2 := by nlinarith
  have hs : 0 < r/(1-r) := div_pos hr (by linarith)
  have hs1 : r/(1-r) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h0 := partial_off h S
  have hu0 := mark_nonneg h.nonneg S
  have hroom := room_bounds (G := G) h.rows A
  set W := rest G m r S A with hW
  have hW0 (B : Finset R) : 0 < W B := count_pos h0.nonneg (vac_pos hs h0.rows) _
  have hdn := del_pos hr n
  have hdn1 := del_pos hr (n+1)
  have hd2 : del r (n+1) ≤ del r 2 := del_anti hr h1.le (by omega)
  have hd20 := del_pos hr 2
  have hce (i : R) (hi : i ∈ A) : #(A.erase i) = n := by rw [card_erase_of_mem hi, hA]; rfl
  have hM : 0 < r/(1-r^2) := by positivity
  have hM1 : r/(1-r^2) ≤ 2/3 := by rw [div_le_iff₀ ha]; nlinarith
  have hgood := avoid (L := L) hs (scalar_below hs hs1)
  have hquot : ∀ B ⊆ A, ∀ i ∈ A, i ∉ B → W (insert i B) ≤ r/(1-r^2) * W B := by
    intro B' _ i hi hiB
    have e : A \ insert i B' = (A \ B').erase i := by
      ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    simp only [hW, rest, e]
    have := (deletion hs (mem_sdiff.mpr ⟨hi, hiB⟩) (hgood _) h0).1
    rwa [rate_eq hr h1] at this
  set U := r*(1+r^2) with hU
  have hU0 : 0 < U := by positivity
  have hU1 : U * (1/r - r + del r n) ≤ 1 := by
    have a1 : del r n ≤ del r 1 := del_anti hr h1.le hn1
    have a2 : U * (1/r - r + del r 1) = 1 := by rw [del_one hr, hU]; field_simp; ring
    exact (mul_le_mul_of_nonneg_left (by linarith) hU0.le).trans a2.le
  have hc20 : 0 ≤ coeff A (mark S m) W 2 :=
    coeff_nonneg (fun i _ => hu0 i) (fun B _ => (hW0 B).le) 2
  have hc : 0 < (1+r^2)/r := by positivity
  have main : ∑ i ∈ A, mark S m i * ((1/r - r + del r n * room G m A) * W {i} - W ∅) ≤
      2 * ((1+r^2)/r * del r 2) * coeff A (mark S m) W 2 + ∑ i ∈ A, mark S m i * ((0:ℝ) * W {i}) -
        ∑ i ∈ A, mark S m i * max (W ∅ - W {i}/U) 0 := by
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
    · refine le_trans ?_ (sub_le_sub_right (le_add_of_nonneg_left (by positivity)) _)
      rw [← sum_sub_distrib]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hu0 i)
      obtain ⟨k, hk⟩ := card_eq_one.mp (hce i hi)
      have hik : i ≠ k := by
        rintro rfl
        exact notMem_erase i A (hk ▸ mem_singleton_self i)
      have hAe : A = {i, k} := by rw [← insert_erase hi, hk]
      have two := row_two hr h2 hik h S (by rw [← hAe]; exact hS)
      rw [count_strip_off, count_strip_off, ← hAe] at two
      have w1 : W {i} = FreeLabel.count G (off S m) (vac (r/(1-r)) (off S m)) {k} := by
        simp only [hW, rest, sdiff_singleton_eq_erase, hk]
      have w0 : W ∅ = FreeLabel.count G (off S m) (vac (r/(1-r)) (off S m)) A := by
        simp only [hW, rest, sdiff_empty]
      rw [← w1, ← w0] at two
      rw [zero_mul]
      rcases le_total (W ∅ - W {i}/U) 0 with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']
        have b1 : (1/r - r + del r 1) * W {i} ≤ W {i}/U := by
          rw [le_div_iff₀ hU0]
          have := mul_le_mul_of_nonneg_right hU1 (hW0 {i}).le
          linarith
        have b2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hdn.le hroom.2) (hW0 {i}).le
        linarith
    · have ms := main_sum (E := fun _ => 0) hr h1 hA hn2 h S hS (Or.inl rfl) hU0 hU1
        (fun i _ => le_rfl) fun i hi => by
          have := err_drop (e := fun _ => 0) (η := 2 * del r n) hr h1 hi h S hS
            (by rw [hce i hi]) (by
              have low := err_low (e := fun _ => 0) (η := 2 * del r n) hr h1 hi h0 (fun a => by
                have := ring_avoid (L := L) hr h2 (card_pos.mp (by rw [hce i hi]; omega)) G (off S m) h0
                  (nbr G ⟨i, a⟩) (load_part_le h0 _ _)
                rw [hce i hi] at this ⊢
                simpa using this)
              simpa only [rest, sdiff_singleton_eq_erase, sdiff_empty] using low)
          rw [hce i hi] at this
          simpa only [err, mul_zero, sum_const_zero] using this
      refine ms.trans (sub_le_sub_right (add_le_add_left ?_ _) _)
      refine mul_le_mul_of_nonneg_right ?_ hc20
      have := mul_le_mul_of_nonneg_left (del_anti hr h1.le hn2) hc.le
      linarith
  set A0 := (1-r) + del r (n+1) * room G m A with hA0
  have hA0' : A0 ≤ (1-r) + del r 2 := by
    have := mul_le_of_le_one_right hdn1.le hroom.2
    linarith
  have hA00 : 0 ≤ A0 := by have := mul_nonneg hdn1.le hroom.1; linarith
  have hdr : 16 * del r 2 ≤ r := by
    have : del r 2 ≤ r^5 := by
      rw [del_two hr]
      exact div_le_self (by positivity) (by nlinarith [pow_pos hr 4, pow_pos hr 2])
    have : r^4 ≤ (1/2)^4 := pow_le_pow_left₀ hr.le h2 4
    nlinarith
  obtain ⟨x1, x2, x3⟩ := expand (E := fun _ => 0) hr h1 h S hS hM.le (by linarith) hquot
    (fun i _ => le_rfl) (by positivity) le_rfl (by
      have p4 : r^4 ≤ (1-r)^4 := pow_le_pow_left₀ hr.le (by linarith) 4
      have : A0*r^4 ≤ 1*r^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith) main
  rw [← hW, ← hA0] at x1
  rw [← hW] at x2 x3
  rw [hA]
  set X := poly A (mark S m) W r with hX
  set Y := FreeLabel.count G (off S m) (vac (r/(1-r)) m) A with hY
  set σ := ∑ i ∈ A, mark S m i with hσ
  have hσ1 := sub_nonneg.mpr hS
  set c0 := W ∅ with hc0
  have hW00 : 0 < c0 := hW0 ∅
  set J := ∑ i ∈ A, mark S m i * max (c0 - W {i}/U) 0 with hJ
  have hJ0 : 0 ≤ J := sum_nonneg fun i _ => mul_nonneg (hu0 i) (le_max_right _ _)
  have hp0 := pairs_nonneg (A := A) hu0
  -- the quadratic term
  have hquad : quad r A0 (2 * ((1+r^2)/r * del r 2)) 0 (r/(1-r^2)) ≤ -slack r := by
    rw [slack, neg_neg]
    unfold quad
    have : 0 ≤ (r/(1-r^2))^3/60/(1-r/(1-r^2)/6) := div_nonneg (by positivity) (by linarith)
    gcongr
  have hb : 0 < 1 - 2*r^2 := by nlinarith
  have hm0 : 0 ≤ slack r := by
    have h3 := slack_ge hr h2
    have : 0 ≤ (1-2*r)*(1-r/2)*(1-r^2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha.le
    exact nonneg_of_mul_nonneg_left (this.trans h3) hb
  have hm1 : slack r ≤ 1 := by
    unfold slack quad
    have : 0 ≤ (r/(1-r^2))^3/60/(1-r/(1-r^2)/6) := div_nonneg (by positivity) (by linarith)
    have a1 : 0 < 1-r := by linarith
    have : 0 ≤ ((1-r) + del r 2)*r^2 + r*(2 * ((1+r^2)/r * del r 2)) +
      (((1-r) + del r 2)*r^3 + (1-r)^3)*(r/(1-r^2)/3) +
      (((1-r) + del r 2)*r^5 + (1-r)^5)*((r/(1-r^2))^3/60/(1-r/(1-r^2)/6)) := by positivity
    nlinarith
  have hc2 : r^2 * (pairs A (mark S m) * c0 - J) ≤ 2 * coeff A (mark S m) W 2 := by
    have a1 : (r/(1+r^2)) * ∑ i ∈ A, mark S m i * ((∑ k ∈ A.erase i, mark S m k) * W {i}) ≤
        2 * coeff A (mark S m) W 2 := by
      rw [coeff_two, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [mul_left_comm, sum_mul, mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (hu0 i)
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hu0 k)
      have e : A \ insert k {i} = (A \ {i}).erase k := by
        ext y; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
      have := count_le_erase hr h1 h0 (show k ∈ A \ {i} by rwa [sdiff_singleton_eq_erase])
      simp only [hW, rest, e]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, le_div_iff₀ hr] at this
      linarith
    refine le_trans ?_ a1
    have a2 : U * (pairs A (mark S m) * c0 - J) ≤
        ∑ i ∈ A, mark S m i * ((∑ k ∈ A.erase i, mark S m k) * W {i}) := by
      rw [pairs, hJ, sum_mul, ← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have v0 : 0 ≤ ∑ k ∈ A.erase i, mark S m k := sum_nonneg fun k _ => hu0 k
      have v1 : ∑ k ∈ A.erase i, mark S m k ≤ 1 :=
        (sum_le_sum_of_subset_of_nonneg (erase_subset i A) fun k _ _ => hu0 k).trans hS
      have m1 := le_max_left (c0 - W {i}/U) 0
      have m0 := le_max_right (c0 - W {i}/U) 0
      set K := max (c0 - W {i}/U) 0
      set V := ∑ k ∈ A.erase i, mark S m k
      have m2 : U * (c0 - K) ≤ W {i} := by
        have := mul_le_mul_of_nonneg_left (show c0 - K ≤ W {i}/U by linarith) hU0.le
        rwa [mul_div_cancel₀ _ hU0.ne'] at this
      have m3 := mul_le_mul_of_nonneg_left m2 v0
      have m4 := mul_le_mul_of_nonneg_right v1 (mul_nonneg hU0.le m0)
      have := mul_le_mul_of_nonneg_left (show U*(V*c0 - K) ≤ V * W {i} by linarith) (hu0 i)
      linarith
    have := mul_le_mul_of_nonneg_left a2 (show 0 ≤ r/(1+r^2) by positivity)
    refine le_trans (le_of_eq ?_) this
    rw [hU]; field_simp
  -- the upper bound for the total
  have total : (1-2*r^2)*X ≤ (1-r^2)*c0 := by
    have hcon (j : ℕ) := contraction (fun i _ => hu0 i) hS (fun B _ => (hW0 B).le) hM.le hquot j
    have hcn (j : ℕ) : 0 ≤ coeff A (mark S m) W j :=
      coeff_nonneg (fun i _ => hu0 i) (fun B _ => (hW0 B).le) j
    have g := geom_part (f := fun j => coeff A (mark S m) W j * r^j) (q := r/(1-r^2)*r) (k := 0)
      (N := #A+3) (fun j => mul_nonneg (hcn j) (by positivity)) (fun j _ => by
        have h1 : coeff A (mark S m) W (j+1) ≤ r/(1-r^2) * coeff A (mark S m) W j := by
          have := hcon j
          nlinarith [hcn (j+1), mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (hcn (j+1))]
        have := mul_le_mul_of_nonneg_right h1 (pow_pos hr (j+1)).le
        refine this.trans (le_of_eq (by ring))) (Nat.zero_le _)
    rw [hX, poly_eq, range_eq_Ico]
    have e0 : coeff A (mark S m) W 0 = c0 := by simp [coeff, hc0]
    simp only [pow_zero, mul_one, e0] at g
    have := mul_le_mul_of_nonneg_left g ha.le
    refine le_trans (le_of_eq ?_) this
    rw [← mul_assoc]
    congr 1
    field_simp; ring
  have hX0 : 0 < X := (count_pos (G := G) h.nonneg (vac_pos hs h.rows) A).trans_le x2
  have hbr : 0 ≤ A0 + (del r (n+1) + η)*(1-σ) + gain r * pairs A (mark S m) := by
    have := gain_nonneg hr h2
    positivity
  refine (mul_le_mul_of_nonneg_left x2 hbr).trans ?_
  simp only [zero_mul, mul_zero, sum_const_zero, add_zero] at x1
  have y1 := mul_le_mul_of_nonneg_right hquad hc20
  have y2 := mul_le_mul_of_nonneg_left hc2 hm0
  have y3 : (del r (n+1) + η)*(1-σ)*X ≤ (1-A0)*(1-σ)*c0 := by
    have : (del r (n+1) + η)*X ≤ (1-A0)*c0 := by
      have b1 : X ≤ 3/2*c0 := by
        have r4 : r^2 ≤ 1/4 := by nlinarith
        have := mul_le_mul_of_nonneg_right (show 1-r^2 ≤ (1-2*r^2)*(3/2) by linarith) hW00.le
        exact le_of_mul_le_mul_left (show (1-2*r^2)*X ≤ (1-2*r^2)*(3/2*c0) by linarith) hb
      have b2 := mul_le_mul_of_nonneg_left b1 (add_nonneg hdn1.le hη)
      have b3 := mul_le_mul_of_nonneg_right (show (del r (n+1) + η)*(3/2) ≤ 1-A0 by linarith) hW00.le
      linarith
    have := mul_le_mul_of_nonneg_left this hσ1
    linarith
  have y4 : gain r * X ≤ slack r * r^2/2 * c0 := by
    have b1 := mul_le_mul_of_nonneg_right (slack_ge hr h2) hX0.le
    have b2 := mul_le_mul_of_nonneg_left total hm0
    have b3 : (1-2*r)*(1-r/2)*X ≤ slack r * c0 := by
      have : (1-r^2)*((1-2*r)*(1-r/2)*X) ≤ (1-r^2)*(slack r * c0) := by linarith
      exact le_of_mul_le_mul_left this ha
    have := mul_le_mul_of_nonneg_left b3 (show 0 ≤ r^2/2 by positivity)
    calc gain r * X = r^2/2 * ((1-2*r)*(1-r/2)*X) := by unfold gain; ring
      _ ≤ _ := this
      _ = _ := by ring
  have y5 := mul_le_mul_of_nonneg_left y4 hp0
  have y6 : slack r * r^2/2 * J ≤ (1-A0)*J := by
    refine mul_le_mul_of_nonneg_right ?_ hJ0
    have := mul_le_mul_of_nonneg_right hm1 (sq_nonneg r)
    nlinarith
  linarith

/-- From a better avoidance bound to the occupancies. -/
theorem occ_of {r t p : ℝ} {e : (Σ r, L r) → ℝ} (hr : 0 < r) (h2 : r ≤ 1/2) (hG : IsSystem G μ)
    (hR : 3 ≤ Fintype.card R) (hrt : t = r/(1-r)^2) (he0 : ∀ v, 0 ≤ e v) (hep : ∀ v, e v ≤ p)
    (av : ∀ i a, ((1-r) + del r #((univ : Finset R).erase i) * room G μ (univ.erase i) +
      del r #((univ : Finset R).erase i) * (1 - ∑ k ∈ univ.erase i, mark (nbr G ⟨i, a⟩) μ k) + e ⟨i, a⟩) *
      FreeLabel.count G μ (vac (r/(1-r)) μ) (univ.erase i) ≤
        FreeLabel.count G (off (nbr G ⟨i, a⟩) μ) (vac (r/(1-r)) μ) (univ.erase i)) :
    1/t * (1 / ((1/r - r + 2*del r 2)*(1/r - r + 2*del r 2 + 2*p))) * ∑ y, μ y * e y ≤
      ∑ i, (occupancy G μ t i - ringOcc (Fintype.card R) t) := by
  have hμ := isSystem_partial hG
  have h1 : r < 1 := by linarith
  have ht : 0 < t := by rw [hrt]; exact div_pos hr (pow_pos (by linarith) 2)
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card R = n+1 := ⟨Fintype.card R - 1, by omega⟩
  have hvac := vac_full hG hr h1 hrt
  have hC0 : 0 < 1/r - r := by
    have : 1 < 1/r := by rw [lt_div_iff₀ hr]; linarith
    linarith
  have hd2 := del_pos hr 2
  set B := 1/r - r + 2*del r 2 with hB
  have hB0 : 0 < B := by positivity
  have row (i : R) : 1/t * (1 / (B*(B + 2*p))) * ∑ a, μ ⟨i, a⟩ * e ⟨i, a⟩ ≤
      occupancy G μ t i - ringOcc (Fintype.card R) t := by
    have hcard : #((univ : Finset R).erase i) = n := by
      rw [card_erase_of_mem (mem_univ i), card_univ, hn]; rfl
    have low := err_low (e := fun y => -e y) (η := del r n) hr h1 (mem_univ i) hμ (fun a => by
      have := av i a
      rw [hcard] at this ⊢
      rw [sub_neg_eq_add]
      exact this)
    obtain ⟨r1, r2⟩ := full_room hG i (card_pos.mp (by rw [hcard]; omega))
    rw [hcard, show mass μ i = 2 from hG.rows i] at low
    rw [hvac] at low
    have hK := count_pos (G := G) hG.nonneg (fun _ : R => one_div_pos.mpr ht) (univ.erase i)
    have hT := count_pos (G := G) hG.nonneg (fun _ : R => one_div_pos.mpr ht) univ
    rw [occupancy_eq hG.nonneg ht, hn, ringOcc_eq ht hr h1 hrt]
    set K := FreeLabel.count G μ (fun _ => 1/t) (univ.erase i)
    set T := FreeLabel.count G μ (fun _ => 1/t) univ
    have hd := del_pos hr n
    have hdn : del r n ≤ del r 2 := del_anti hr h1.le (by omega)
    set s := ∑ a, μ ⟨i, a⟩ * e ⟨i, a⟩ with hs
    have hE : err μ (fun y => -e y) i = -s := by
      rw [err, hs, ← sum_neg_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [hE] at low
    have hs0 : 0 ≤ s := sum_nonneg fun a _ => mul_nonneg (hμ.nonneg _) (he0 _)
    have hs2 : s ≤ 2*p := by
      refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hep _) (hμ.nonneg _)).trans ?_
      rw [← sum_mul]
      exact (congrArg (· * p) (hG.rows i)).le
    set Bn := 1/r - r + 2*del r n with hBn
    have hBn0 : 0 < Bn := by positivity
    have hBB : Bn ≤ B := by linarith
    have low2 : (Bn + s) * K ≤ T := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hK.le) low
      have g1 := mul_le_mul_of_nonneg_left r1 hd.le
      linarith
    have q1 : K/T ≤ 1/(Bn + s) := by
      rw [div_le_div_iff₀ hT (by positivity)]; linarith
    have q2 : 1 / (B*(B + 2*p)) * s ≤ 1/Bn - 1/(Bn + s) := by
      have : 1/Bn - 1/(Bn + s) = s / (Bn*(Bn + s)) := by
        field_simp; ring
      rw [this, div_mul_eq_mul_div, one_mul]
      refine div_le_div_of_nonneg_left hs0 (by positivity) ?_
      exact mul_le_mul hBB (by linarith) (by positivity) hB0.le
    have := mul_le_mul_of_nonneg_left (show 1 / (B*(B + 2*p)) * s ≤ 1/Bn - K/T by linarith)
      (one_div_pos.mpr ht).le
    rw [mul_div_assoc]
    linarith
  rw [Fintype.sum_sigma, mul_sum]
  exact sum_le_sum fun i _ => row i

end Weight

end GainPart
