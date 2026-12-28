import Core

/-!
# The mean loss

`Λ(θ) ≤ W(θ) = 1 + 0.323 θ + 0.064 θ²` in the discrete form that the rounds need.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Thick
open Finset Function Sys
noncomputable section

/-- `e^(θL) ≤ 1 + θL + θ²(e^L - 1 - L)` for `0 ≤ θ ≤ 1`, `L ≥ 0` -/
lemma exp_two {θ L : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hL : 0 ≤ L) :
    Real.exp (θ * L) ≤ 1 + θ * L + θ ^ 2 * (Real.exp L - 1 - L) := by
  have key : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun L => 1 + θ * L + θ ^ 2 * (Real.exp L - 1 - L)
      - Real.exp (θ * L)) (θ + θ ^ 2 * (Real.exp x - 1) - Real.exp (θ * x) * θ) x := fun x _ => by
    have h2 : HasDerivAt (fun L : ℝ => θ * L) θ x := by simpa using (hasDerivAt_id x).const_mul θ
    have h3 := ((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)
    have h4 := ((h2.const_add 1).add (h3.const_mul (θ ^ 2))).sub h2.exp
    exact h4
  -- `e^(θx) ≤ 1 - θ + θ e^x`
  have conv : ∀ x : ℝ, Real.exp (θ * x) ≤ 1 + θ * (Real.exp x - 1) := fun x => by
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ x) (sub_nonneg.2 h1) h0
      (sub_add_cancel 1 θ)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    linarith
  have mono : MonotoneOn (fun L => 1 + θ * L + θ ^ 2 * (Real.exp L - 1 - L) - Real.exp (θ * L))
      (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(key x (le_of_lt hx)).deriv]
    have := mul_le_mul_of_nonneg_right (conv x) h0
    nlinarith
  have := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hL) hL
  simp at this
  linarith

namespace Cst
variable (a : Cst)

lemma sum_inv : ∑ i : Fin a.T, a.ε * (1 / a.σ i) ≤ 2 * Real.log 2 := by
  have h1 : ∀ i ∈ range a.T, a.ε * (1 / a.σ i)
      ≤ (-(2 * Real.log (a.σ (i + 1)))) - (-(2 * Real.log (a.σ i))) := fun i hi => by
    have hi' := mem_range.1 hi
    have s0 := a.σ_pos hi'.le
    have s1 := a.σ_pos (Nat.succ_le_of_lt hi')
    have h2 := Real.log_le_sub_one_of_pos (div_pos s1 s0)
    rw [Real.log_div s1.ne' s0.ne'] at h2
    have h3 : a.σ (i + 1) / a.σ i - 1 = -(a.ε * (1 / a.σ i)) / 2 := by
      rw [a.σ_succ]; field_simp; ring
    change Real.log (a.σ (i + 1)) - _ ≤ _ at h2
    linarith [h3 ▸ h2]
  rw [Fin.sum_univ_eq_sum_range fun i => a.ε * (1 / a.σ i)]
  refine (sum_le_sum h1).trans ?_
  rw [sum_range_sub fun i => -(2 * Real.log (a.σ i))]
  have e0 : a.σ 0 = 1 := by simp [σ]
  have e1 : a.σ a.T = 2⁻¹ := by unfold σ; rw [a.hT]; norm_num
  rw [e0, e1, Real.log_one, Real.log_inv]; linarith

lemma sum_log : ∑ i : Fin a.T, a.ε * (-Real.log (a.σ i)) ≤ 1 - Real.log 2 := by
  have h1 : ∀ i ∈ range a.T, a.ε * (-Real.log (a.σ i))
      ≤ 2 * (a.σ (i + 1) * Real.log (a.σ (i + 1)) - a.σ (i + 1))
        - 2 * (a.σ i * Real.log (a.σ i) - a.σ i) := fun i hi => by
    have hi' := mem_range.1 hi
    have s0 := a.σ_pos hi'.le
    have s1 := a.σ_pos (Nat.succ_le_of_lt hi')
    have h2 := Real.log_le_sub_one_of_pos (div_pos s0 s1)
    rw [Real.log_div s0.ne' s1.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 s1.le
    have h4 : a.σ (i + 1) * (a.σ i / a.σ (i + 1) - 1) = a.σ i - a.σ (i + 1) := by field_simp
    rw [h4] at h3
    have h5 : a.σ i = a.σ (i + 1) + a.ε / 2 := by rw [a.σ_succ]; ring
    have h6 : a.σ i * Real.log (a.σ i)
        = a.σ (i + 1) * Real.log (a.σ i) + a.ε / 2 * Real.log (a.σ i) := by
      nth_rewrite 1 [h5]; ring
    linarith
  rw [Fin.sum_univ_eq_sum_range fun i => a.ε * (-Real.log (a.σ i))]
  refine (sum_le_sum h1).trans ?_
  rw [sum_range_sub fun i => 2 * (a.σ i * Real.log (a.σ i) - a.σ i)]
  have e0 : a.σ 0 = 1 := by simp [σ]
  have e1 : a.σ a.T = 2⁻¹ := by unfold σ; rw [a.hT]; norm_num
  rw [e0, e1, Real.log_one, Real.log_inv]; linarith

/-- **The mean loss.** -/
theorem riemann {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∑ i : Fin a.T, a.ε * (a.σ i) ^ (-(θ + a.ζ)) ≤ 2 ^ a.ζ * Wt θ := by
  have hζ := a.ζ0
  have s1 : ∀ i : Fin a.T, a.ε * (a.σ i) ^ (-(θ + a.ζ)) ≤ 2 ^ a.ζ * (a.ε
      + (θ - θ ^ 2) * (a.ε * (-Real.log (a.σ i))) + θ ^ 2 * (a.ε * (1 / a.σ i) - a.ε)) := by
    intro i
    have s0 := a.σ_pos i.2.le
    have s2 := a.σ_ge i.2.le
    have s3 := a.σ_le i.2.le
    have hL : 0 ≤ -Real.log (a.σ i) := by
      have := Real.log_nonpos s0.le s3; linarith
    have h2 := exp_two h0 h1 hL
    have e1 : Real.exp (-Real.log (a.σ i)) = 1 / a.σ i := by
      rw [Real.exp_neg, Real.exp_log s0, one_div]
    have e2 : Real.exp (θ * -Real.log (a.σ i)) = (a.σ i) ^ (-θ) := by
      rw [Real.rpow_def_of_pos s0]; congr 1; ring
    rw [e1, e2] at h2
    have h3 : (a.σ i) ^ (-(θ + a.ζ)) = (a.σ i) ^ (-θ) * (a.σ i) ^ (-a.ζ) := by
      rw [← Real.rpow_add s0]; congr 1; ring
    have h4 : (a.σ i) ^ (-a.ζ) ≤ 2 ^ a.ζ := by
      rw [Real.rpow_neg s0.le, ← Real.inv_rpow s0.le]
      refine Real.rpow_le_rpow (inv_nonneg.2 s0.le) ?_ hζ.le
      rw [inv_le_comm₀ s0 two_pos]; linarith
    rw [h3]
    have h5 := mul_le_mul h2 h4 (Real.rpow_nonneg s0.le _) ((Real.rpow_nonneg s0.le _).trans h2)
    have h6 := mul_le_mul_of_nonneg_left h5 a.ε0.le
    refine h6.trans (le_of_eq (by ring))
  refine (sum_le_sum fun i _ => s1 i).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg two_pos.le _)
  have e3 : ∑ i : Fin a.T, (a.ε + (θ - θ ^ 2) * (a.ε * (-Real.log (a.σ i)))
        + θ ^ 2 * (a.ε * (1 / a.σ i) - a.ε))
      = ∑ _i : Fin a.T, a.ε + (θ - θ ^ 2) * (∑ i : Fin a.T, a.ε * (-Real.log (a.σ i)))
        + θ ^ 2 * (∑ i : Fin a.T, a.ε * (1 / a.σ i) - ∑ _i : Fin a.T, a.ε) := by
    rw [sum_add_distrib, sum_add_distrib, mul_sum, ← sum_sub_distrib, mul_sum]
  rw [e3]
  have e : ∑ _i : Fin a.T, a.ε = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, a.hT]
  rw [e]
  have t1 := a.sum_inv
  have t2 := a.sum_log
  have hθ : 0 ≤ θ - θ ^ 2 := by nlinarith
  have u1 := mul_le_mul_of_nonneg_left t2 hθ
  have u2 := mul_le_mul_of_nonneg_left t1 (sq_nonneg θ)
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  unfold Wt
  have v1 : (θ - θ ^ 2) * (1 - Real.log 2) ≤ (θ - θ ^ 2) * (3069 / 10000) :=
    mul_le_mul_of_nonneg_left (by linarith) hθ
  have v2 : θ ^ 2 * (2 * Real.log 2) ≤ θ ^ 2 * (13863 / 10000) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg θ)
  nlinarith

end Cst
end
end Thick
