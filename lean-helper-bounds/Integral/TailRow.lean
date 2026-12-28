import Integral.Grid
import Integral.TailPolys

/-! The level l = 2(1+t)/(1+3t) for t at least 14/5, with price zero up to
free mass 1-1/t and the full price above. -/
namespace Integral

theorem tail_level {t : ℝ} (h : 14/5 ≤ t) : Rows.Level t (2*(1+t)/(1+3*t)) := by
  have hd : 0 < 1 + 3*t := by linarith
  have hJ : 3*(2*(1+t)/(1+3*t))-2 = 4/(1+3*t) := by field_simp; ring
  refine ⟨by rw [hJ]; positivity, ?_, ?_, fun f hf0 hf1 => ?_⟩
  · rw [div_le_one hd]; linarith
  · rw [hJ, div_mul_eq_mul_div, div_le_iff₀ hd]; linarith
  have hs : 0 ≤ t - 14/5 := by linarith
  have tt : 14/5 + (t - 14/5) = t := by ring
  have hft : 0 < f + t := by linarith
  have hTf : 0 < 1 + t + f := by linarith
  have ht : 0 < t := by linarith
  have hf2 : 0 < 2 - f := by linarith
  have hf3 : 0 ≤ 1 - f := by linarith
  rcases le_total (t*f) (t-1) with c | c
  · refine ⟨0, le_rfl, by rw [hJ]; positivity, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← sub_nonneg]
      refine nonneg_of_mul_nonneg_left (b := 1+3*t)
        ((show 0 ≤ 4*(t-1-t*f) by linarith).trans_eq ?_) hd
      field_simp
      ring
    · have q := lowMid (f := f) hs rfl rfl (by rw [tt]; positivity) (by rw [tt]; linarith)
      rw [tt] at q
      rw [← sub_nonneg]
      refine nonneg_of_mul_nonneg_left (b := (1+3*t)*((f+t)*(1+t+f)))
        ((mul_nonneg (show 0 ≤ 2*f by linarith) q).trans_eq ?_) (by positivity)
      field_simp
      ring
    · intro fl
      have a : 0 ≤ t - 2 - t*f := by nlinarith [mul_nonneg hs ht.le]
      rw [← sub_nonneg]
      refine nonneg_of_mul_nonneg_left (b := (1+3*t)*(f+t))
        ((show 0 ≤ 2*f*(1+t)*(t-2-t*f) by positivity).trans_eq ?_) (by positivity)
      field_simp
      ring
    · intro fl
      have q := lowHigh (f := f) hs rfl rfl (by rw [tt]; linarith) (by rw [tt]; linarith)
      rw [tt] at q
      rw [← sub_nonneg]
      refine nonneg_of_mul_nonneg_left (b := (1+3*t)*(f+t))
        ((mul_nonneg zero_le_two q).trans_eq ?_) (by positivity)
      field_simp
      ring
    · intro fl x hx
      have q := lowCross (f := f) hs rfl rfl (by rw [tt]; linarith) (by rw [tt]; linarith)
      rw [tt] at q
      have hh : 0 < (1+t)*(f+t) + ((2+t)*f-1) := by positivity
      rw [cross_bump hft.ne' hh.ne' hx, hx, ← sub_nonneg]
      refine nonneg_of_mul_nonneg_left (b := (f+t)*((1+t)*(f+t) + ((2+t)*f-1)))
        ?_ (by positivity)
      rw [clear_cross _ _ _ _ _ _ _ hft.ne' hh.ne']
      refine nonneg_of_mul_nonneg_left (b := 1+3*t)
        ((mul_nonneg (show 0 ≤ 2*(1+t) by linarith) q).trans_eq ?_) hd
      field_simp
      ring
  · have fl0 : 0 < (2+t)*f-1 := by nlinarith
    refine ⟨3*(2*(1+t)/(1+3*t))-2, by rw [hJ]; positivity, le_rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hJ]
    · rw [← sub_nonneg]
      refine nonneg_of_mul_nonneg_left (b := 1+3*t) (le_of_eq ?_) hd
      field_simp
      ring
    · have q := highMid (f := f) hs rfl rfl (by rw [tt]; linarith) hf3
      rw [tt] at q
      rw [← sub_nonneg]
      refine nonneg_of_mul_nonneg_left (b := (1+3*t)*((f+t)*(1+t+f)))
        ((mul_nonneg (show 0 ≤ 2*(2-f)*(1-f) by positivity) q).trans_eq ?_) (by positivity)
      field_simp
      ring
    · intro fl
      linarith
    · intro fl
      have q := highHigh (f := f) hs rfl rfl (by rw [tt]; linarith) hf3
      rw [tt] at q
      rw [← sub_nonneg]
      refine nonneg_of_mul_nonneg_left (b := (1+3*t)*(f+t))
        ((mul_nonneg (show 0 ≤ 2*(2-f) by positivity) q).trans_eq ?_) (by positivity)
      field_simp
      ring
    · intro fl x hx
      have q := highCross (f := f) hs rfl rfl (by rw [tt]; linarith) hf3
      rw [tt] at q
      have hh : 0 < (1+t)*(f+t) + ((2+t)*f-1) := by positivity
      rw [cross_bump hft.ne' hh.ne' hx, hx, ← hJ, ← sub_nonneg]
      refine nonneg_of_mul_nonneg_left (b := (f+t)*((1+t)*(f+t) + ((2+t)*f-1)))
        ?_ (by positivity)
      rw [clear_cross _ _ _ _ _ _ _ hft.ne' hh.ne', hJ]
      refine nonneg_of_mul_nonneg_left (b := 1+3*t)
        ((mul_nonneg (show 0 ≤ 2*(2-f)*(1-f) by positivity) q).trans_eq ?_) hd
      field_simp
      ring

end Integral
