import Weight.FinalInputs

/-! # Averaging the normalized error over a single row -/

open Finset
noncomputable section
namespace Weight.Final

private theorem tangent {z p b x : ℝ} (hz : 0 < z) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    f z p b + ((z+2*p)/(z+2*b)^2)*(b-x) ≤ f z p x := by
  have hd : 0 < z+2*b := by positivity
  have ht : 0 < z+2*x := by positivity
  unfold f
  field_simp
  nlinarith only [mul_nonneg (show 0 ≤ z+2*p by positivity) (sq_nonneg (x-b))]

/-- The mean is truncated only after averaging. The conclusion compares
with the weighted numerator before division by the common count D. -/
theorem mean {ι : Type*} [Fintype ι] {w x e : ι → ℝ} {D W z p l : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = W) (hW : 0 < W) (hD : 0 < D)
    (hz : 0 < z) (hl : 0 ≤ l) (hlp : l ≤ p)
    (hx : ∀ i, l ≤ x i / D) (he : ∀ i, 0 ≤ e i)
    (hf : ∀ i, f z p (x i / D) ≤ e i) :
    ∃ b, l ≤ b ∧ b ≤ p ∧ W*b*D ≤ ∑ i, w i * x i ∧ W*f z p b ≤ ∑ i, w i * e i := by
  let t := ∑ i, w i * (x i / D)
  let b := t/W
  have hb : W*b = t := mul_div_cancel₀ _ hW.ne'
  have hlow : l ≤ b := by
    apply le_of_mul_le_mul_left _ hW
    rw [hb]
    calc
      W*l = ∑ i, w i * l := by rw [← sum_mul, hs]
      _ ≤ t := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw i)
  have heq : W*b*D = ∑ i, w i * x i := by
    rw [hb, show t = (∑ i, w i * x i) / D by simp only [t, sum_div, mul_div_assoc]]
    exact div_mul_cancel₀ _ hD.ne'
  rcases le_total b p with h | h
  · refine ⟨b, hlow, h, heq.le, ?_⟩
    let c := (z+2*p)/(z+2*b)^2
    calc
      _ = ∑ i, w i * (f z p b + c*(b-x i/D)) := by
        have expd (i : ι) : w i * (f z p b + c*(b-x i/D)) =
            w i * f z p b + c*(w i * b - w i * (x i/D)) := by ring
        simp_rw [expd]
        rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, ← sum_mul, hs,
          hb, show (∑ i, w i * (x i / D)) = t from rfl, sub_self, mul_zero, add_zero]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((tangent hz (hl.trans hlp) (hl.trans hlow) (hl.trans (hx i))).trans (hf i)) (hw i)
  · refine ⟨p, hlp, le_rfl, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hW.le) hD.le).trans_eq heq
    · simpa [f] using sum_nonneg (s := univ) (fun i _ => mul_nonneg (hw i) (he i))

end Weight.Final
