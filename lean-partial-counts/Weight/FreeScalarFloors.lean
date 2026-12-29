import Weight.FreeScalarSigns
import Mathlib.Analysis.Complex.Exponential

/-! # Four floor transitions and the two diffuse starting points -/

noncomputable section
namespace Weight.FreeScalar

/-- Taylor bound at one quarter of the argument, as in the two-step
bound of the interval calculation. No dependence on its graph modules. -/
private def upper (x : ℝ) :=
  1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720+x^7/5040+x^8*9/(40320*8)

private theorem exp_lower {M h : ℝ} (hM : 0 ≤ M) (hM' : M ≤ 4) (hh : 0 ≤ h)
    (test : h * upper (M/4)^4 ≤ 1) : h ≤ Real.exp (-M) := by
  have ht : Real.exp (M/4) ≤ upper (M/4) := by
    refine (Real.exp_bound' (by linarith) (by linarith) (n := 8) (by decide)).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num [upper]
  have h4 : Real.exp M ≤ upper (M/4)^4 := by
    have := pow_le_pow_left₀ (Real.exp_pos _).le ht 4
    rw [← Real.exp_natCast_mul, show (↑(4 : ℕ) : ℝ)*(M/4) = M by norm_num; ring] at this
    exact this
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h4 hh).trans test

theorem exp_floor {l M h : ℝ} (hc : FloorCase l M h) : h ≤ Real.exp (-M) := by
  rcases hc with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;>
    apply exp_lower <;> norm_num [upper]

theorem budget_exp {a p q X : ℝ} (hc : Budget a p q X) : a ≤ Real.exp (-X) := by
  rcases hc with ⟨ha,_,_,rfl⟩ | ⟨ha,_,_,rfl⟩ <;>
    apply ha.trans <;> apply exp_lower <;> norm_num [upper]

end Weight.FreeScalar
