import Weight.FinalSum
import Weight.Transfer

/-! # Occupancy, logarithmic derivative and loss on the final interval -/

open Finset Neutral FreeLabel
open scoped Classical
noncomputable section
namespace Weight
open Final

variable {R : Type*} {L : R → Type*} [Fintype R] [∀ i, Fintype (L i)]
  {G : SimpleGraph (Σ i, L i)} {μ e : (Σ i, L i) → ℝ} {r z : ℝ} {m : ℕ}

/-- The final application of the mean bound uses every label, with
no deletion of conflicts or marks in the denominator. -/
theorem Final.Control.row_ratio (c : Control G μ r z m e) (h : Range r z)
    (hG : IsSystem G μ) (hc : Fintype.card R = m+1) (i : R) :
    (z+2*ref r m)*FreeLabel.count G μ (fun _ => z) (univ.erase i) ≤
      (1+err μ e i)*FreeLabel.count G μ (fun _ => z) univ := by
  have ha : #(univ.erase i) = m := by rw [card_erase_of_mem (mem_univ i), card_univ, hc]; rfl
  obtain ⟨b,hl,_,hx,hf⟩ := c.row h hG le_rfl ha (notMem_erase i univ) hG.nonneg
    (show mass μ i = 2 from hG.rows i) two_pos
  have hb : 0 < b := by linarith [rho_low m]
  have hz := h.zpos
  have hE := (err_le hG.nonneg (isSystem_partial hG).rows (cap_bounds m).1 c.bounded i).1
  have hK := count_pos (G := G) hG.nonneg (fun _ => hz) (univ.erase i)
  have he : z+2*ref r m ≤ (1+err μ e i)*(z+2*b) := by
    rw [f, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hf
    linarith
  refine le_trans (mul_le_mul_of_nonneg_right he hK.le) ?_
  rw [mul_assoc, count_row (mem_univ i)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_mul]
  exact add_le_add le_rfl hx

private theorem compare_row {B C D T E : ℝ} (hz : 0 < z) (hC : 0 < C) (hB : C ≤ B)
    (hT : 0 < T) (hE : 0 ≤ E) (h : B*D ≤ (1+E)*T) :
    -(z/C*E) ≤ (1-z*D/T) - (1-z*(1/B)) := by
  have hb := hC.trans_le hB
  have hp : D/T ≤ (1+E)/B := by
    rw [div_le_div_iff₀ hT hb, mul_comm D]
    exact h
  have hu : D/T ≤ 1/B + E/C := by
    rw [add_div] at hp
    exact hp.trans (add_le_add le_rfl (div_le_div_of_nonneg_left hE hC hB))
  have ht := mul_le_mul_of_nonneg_left hu hz.le
  rw [← mul_div_assoc z D T, mul_add, ← mul_div_assoc z E C, ← div_mul_eq_mul_div₀ z E C] at ht
  linarith

theorem occ_final (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    (hl : 627973/1000000 ≤ r) (hu : r ≤ 63/100) :
    -(1/act r/(1/r-r)*(1814/1000*defect G μ)) ≤
      ∑ i, (occupancy G μ (act r) i - ringOcc (Fintype.card R) (act r)) := by
  obtain ⟨m,hc⟩ : ∃ m, Fintype.card R = m+1 := ⟨Fintype.card R - 1, by omega⟩
  have h := range_act hl hu
  have hr := h.pos
  have h1 : r < 1 := by linarith
  have ht := act_pos hr h1
  have hz := h.zpos
  have hC : 0 < 1/r-r := by
    have : 1 < 1/r := by rw [lt_div_iff₀ hr]; linarith
    linarith
  obtain ⟨e,he,hsum⟩ := final_err hG hl hu (by omega : 1 ≤ m)
  have heq : 1/act r+2*ref r m = 1/r-r+2*del r m := by
    have : 0 < 1-r := by linarith
    unfold ref act
    field_simp
    ring
  have row (i : R) : -(1/act r/(1/r-r)*err μ e i) ≤
      occupancy G μ (act r) i - ringOcc (Fintype.card R) (act r) := by
    have hx := he.row_ratio h hG hc i
    rw [heq] at hx
    rw [occupancy_eq hG.nonneg ht, hc, ringOcc_eq ht hr h1 rfl]
    exact compare_row hz hC (by linarith [del_pos hr m])
      (count_pos hG.nonneg (fun _ => hz) _) (err_le hG.nonneg
        (isSystem_partial hG).rows (cap_bounds m).1 he.bounded i).1 hx
  refine le_trans ?_ (sum_le_sum fun i _ => row i)
  have he' : ∑ i, err μ e i = ∑ y, μ y * e y := by rw [Fintype.sum_sigma]; rfl
  rw [sum_neg_distrib, ← mul_sum, he', neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hsum (div_nonneg hz.le hC.le)

/-- The derivative comparison holds at both endpoints as well. -/
theorem deriv_final (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    (hl : 627973/1000000 ≤ r) (hu : r ≤ 63/100) :
    -(289/100*defect G μ) ≤ deriv (ratio G μ) r := by
  have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  have hr : 0 < r := by linarith
  have h1 : 0 < 1-r := by linarith
  rw [(hasDerivAt_ratio hG hr (by linarith)).deriv]
  have h := mul_le_mul_of_nonneg_left (occ_final hG hn hl hu)
    (show 0 ≤ (1+r)/(r*(1-r)) by positivity)
  have he : (1+r)/(r*(1-r)) * -(1/act r/(1/r-r)*(1814/1000*defect G μ)) =
      -(1814/1000/r*defect G μ) := by
    have : 1-r^2 ≠ 0 := by nlinarith
    unfold act
    field_simp
    ring
  rw [he] at h
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hr).mpr (by linarith)) (defect_nonneg (isSystem_partial hG)))) h

theorem ratio_final (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R) :
    MonotoneOn (fun r => ratio G μ r + 289/100 * defect G μ * r)
      (Set.Icc (627973/1000000) (63/100)) := by
  have : Nonempty R := Fintype.card_pos_iff.mp (by omega)
  let c := 289/100 * defect G μ
  have hd {x : ℝ} (hx : x ∈ interior (Set.Icc (627973/1000000 : ℝ) (63/100))) :
      HasDerivAt (fun r => ratio G μ r + c*r) (deriv (ratio G μ) x + c*1) x := by
    rw [interior_Icc] at hx
    exact (hasDerivAt_ratio hG (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.hasDerivAt.add
      ((hasDerivAt_id x).const_mul c)
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_
    (fun x hx => (hd hx).differentiableAt.differentiableWithinAt) fun x hx => ?_
  · have hc : ContinuousOn (fun x : ℝ => c*x) (Set.Icc (627973/1000000) (63/100)) :=
      (continuous_const.mul continuous_id).continuousOn
    refine ((continuousOn_ratio hG).mono fun x (hx : x ∈ Set.Icc (627973/1000000 : ℝ) (63/100)) =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩).add hc
  · rw [(hd hx).deriv]
    rw [interior_Icc] at hx
    dsimp [c]
    linarith [deriv_final hG hn hx.1.le hx.2.le]

theorem final_loss {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
    {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
    (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R)
    {b : ℝ} (hl : 627973/1000000 ≤ b) (hu : b ≤ 63/100) :
    LossOn G μ (627973/1000000) b (289/100 * defect G μ * (b-627973/1000000)) := by
  refine LossOn.of_mono hl (mul_nonneg (by norm_num) (defect_nonneg (isSystem_partial hG))) ?_
  exact (ratio_final hG hn).mono (Set.Icc_subset_Icc le_rfl hu)

end Weight
