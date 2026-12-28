import Integral.GridCheck
import Integral.TailRow
import Integral.Constant

/-! The two-helper estimates give the profile g from t = 299/5000 on. -/
namespace Integral
open Finset

theorem profile_level {last' : List Atom} (Q : ℝ → ℝ → Prop)
    (hl : ∀ t : ℝ, 14/5 ≤ t → ∃ l, Rows.Level t l ∧ Q t (rate last' t))
    (hq : ∀ (t : ℝ) (l : ℚ), Rows.Level t l → Q t (rate (level l) t)) :
    ∀ (L : List (ℤ × ℤ × List Region)) (s : ℤ), gridOk s L →
      ((s :: L.map (·.1)).getLast (List.cons_ne_nil _ _) = 28000) → ∀ t : ℝ, s ≤ 10000*t →
      Q t (profile last' (L.map fun p => ((p.1/10000 : ℚ), level (p.2.1/100000))) t)
  | [], s, _, e, t, ht => by
      simp only [List.map_nil, List.getLast_singleton] at e
      obtain ⟨_, _, q⟩ := hl t (by rw [e] at ht; push_cast at ht; linarith)
      simpa [profile] using q
  | (e', l, R) :: r, s, h, e, t, ht => by
      simp only [gridOk, Bool.and_eq_true] at h
      simp only [List.map_cons, profile]
      split
      · rename_i c
        push_cast at c
        refine hq t (l/100000) ?_
        push_cast
        exact piece_sound h.1 ht (by linarith)
      · rename_i c
        refine profile_level Q hl hq r e' h.2 (by simpa using e) t ?_
        push_cast at c
        linarith [not_lt.mp c]

/-- Every value of the profile after the three-helper range is a certified level. -/
theorem g_level {t : ℝ} (ht : (299/5000:ℝ) ≤ t) :
    ∃ l, Rows.Level t l ∧ g t = (l/2)/(1+t) + (1-l/2)/(2+t) := by
  have key := profile_level (last' := last)
    (fun t v => ∃ l, Rows.Level t l ∧ v = (l/2)/(1+t) + (1-l/2)/(2+t))
    (fun t h => ⟨_, tail_level h, _, tail_level h, rate_last (by linarith)⟩)
    (fun t l h => ⟨l, h, rate_level l t⟩) grid 598 grid_ok (by decide +kernel) t
    (by push_cast; linarith)
  have c : ¬ t < ((299/5000:ℚ):ℝ) := by push_cast; exact not_lt.mpr ht
  simpa only [g, pieces, profile, c, ite_false] using key

theorem g_early {t : ℝ} (ht : t < (299/5000:ℝ)) : g t = 4/(5+10*t) := by
  have c : t < ((299/5000:ℚ):ℝ) := by push_cast; exact ht
  simp only [g, pieces, profile, c, ite_true, rate_early]

/-- The two-helper profile is a certified level from 3/1000 on. -/
theorem g2_level {t : ℝ} (ht : (3/1000:ℝ) ≤ t) :
    ∃ l, Rows.Level t l ∧ g2 t = (l/2)/(1+t) + (1-l/2)/(2+t) := by
  rcases lt_or_ge t (299/5000:ℝ) with c | c
  · have c' : t < ((299/5000:ℚ):ℝ) := by push_cast; exact c
    refine ⟨1, small_level ht c.le, ?_⟩
    simp only [g2, pieces2, profile, c', ite_true, rate_level]
    push_cast
    rfl
  · have c' : ¬ t < ((299/5000:ℚ):ℝ) := by push_cast; exact not_lt.mpr c
    obtain ⟨l, C, e⟩ := g_level c
    refine ⟨l, C, ?_⟩
    simpa only [g, g2, pieces, pieces2, profile, c', ite_false] using e

theorem g3_early {t : ℝ} (ht : t < (42/1000:ℝ)) : g3 t = 4/(5+37/3*t) := by
  have c : t < ((42/1000:ℚ):ℝ) := by push_cast; exact ht
  simp only [g3, pieces3, profile, c, ite_true, rate_early3]

theorem g3_late {t : ℝ} (ht : (42/1000:ℝ) ≤ t) : g3 t = g2 t := by
  have c : ¬ t < ((42/1000:ℚ):ℝ) := by push_cast; exact not_lt.mpr ht
  simp only [g3, g2, pieces3, profile, c, ite_false]

/-- Row form of the profile, from the two-helper estimates alone. -/
theorem Rows.Helped.mean_profile {I U : Type*} [Fintype I] [Fintype U] [DecidableEq I]
    {R : Rows I U} {t : ℝ} (H : R.Helped t) (ht : (299/5000:ℝ) ≤ t) :
    (Fintype.card I : ℝ) * g t ≤ ∑ i, R.r i := by
  obtain ⟨l, C, e⟩ := g_level ht
  rw [e]
  exact Rows.mean_ge (by linarith) H C

theorem Rows.Helped.mean_profile2 {I U : Type*} [Fintype I] [Fintype U] [DecidableEq I]
    {R : Rows I U} {t : ℝ} (H : R.Helped t) (ht : (3/1000:ℝ) ≤ t) :
    (Fintype.card I : ℝ) * g2 t ≤ ∑ i, R.r i := by
  obtain ⟨l, C, e⟩ := g2_level ht
  rw [e]
  exact Rows.mean_ge (by linarith) H C

end Integral
