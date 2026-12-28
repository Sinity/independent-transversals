import Integral.Grid

/-! Kernel evaluation of the whole table. No native code. -/
namespace Integral

theorem grid_ok : gridOk 598 grid := by decide +kernel

theorem small_ok : (Piece 30 100 100000 smallA && Piece 100 598 100000 smallB) = true := by
  decide +kernel

/-- Level one already holds from 3/1000 on, without three helpers. -/
theorem small_level {t : ℝ} (h1 : 3/1000 ≤ t) (h2 : t ≤ 299/5000) : Rows.Level t 1 := by
  have h := small_ok
  rw [Bool.and_eq_true] at h
  have e : (1:ℝ) = ((100000:ℤ):ℝ)/100000 := by norm_num
  rw [e]
  rcases le_total t (1/100) with c | c
  · exact piece_sound h.1 (by push_cast; linarith) (by push_cast; linarith)
  · exact piece_sound h.2 (by push_cast; linarith) (by push_cast; linarith)

end Integral
