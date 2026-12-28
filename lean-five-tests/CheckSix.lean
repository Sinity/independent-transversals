import FourRows.SixTests

#print FourRows.Mix
#print FourRows.Mix.Holds
#print FourRows.Region6
#print FourRows.wP

#check @FourRows.small_fin
#print axioms FourRows.small_fin
#check @FourRows.saturated_triangle
#print axioms FourRows.saturated_triangle
#check @FourRows.scan_all
#print axioms FourRows.scan_all
#check @FourRows.remainder
#print axioms FourRows.remainder

#check @FourRows.wF_eq
#print axioms FourRows.wF_eq

#check @FourRows.Mix.cases
#print axioms FourRows.Mix.cases

#check @FourRows.Mix.row_mass
#print axioms FourRows.Mix.row_mass

#check @FourRows.Mix.stars
#print axioms FourRows.Mix.stars

#check @FourRows.Mix.E_eq
#print axioms FourRows.Mix.E_eq

#check @FourRows.Mix.W_eq
#print axioms FourRows.Mix.W_eq

#check @FourRows.Mix.T_eq
#print axioms FourRows.Mix.T_eq

#check @FourRows.Mix.H_eq
#print axioms FourRows.Mix.H_eq

#check @FourRows.Mix.Z_eq
#print axioms FourRows.Mix.Z_eq

#check @FourRows.Mix.L_eq
#print axioms FourRows.Mix.L_eq

#check @FourRows.Mix.P_eq
#print axioms FourRows.Mix.P_eq

#check @FourRows.Mix.Δ_eq
#print axioms FourRows.Mix.Δ_eq

#check @FourRows.Mix.Δ_nonneg
#print axioms FourRows.Mix.Δ_nonneg

#check @FourRows.Mix.paths_le
#print axioms FourRows.Mix.paths_le

#check @FourRows.Mix.squares_le
#print axioms FourRows.Mix.squares_le

#check @FourRows.Mix.margin
#print axioms FourRows.Mix.margin

#check @FourRows.Mix.coord_nonneg
#print axioms FourRows.Mix.coord_nonneg

#check @FourRows.Mix.slack
#print axioms FourRows.Mix.slack

#check @FourRows.Mix.base_nonneg
#print axioms FourRows.Mix.base_nonneg

#check @FourRows.margin_sharp
#print axioms FourRows.margin_sharp

#check @FourRows.toMix_holds
#print axioms FourRows.toMix_holds

#check @FourRows.sixCliques_holds
#print axioms FourRows.sixCliques_holds

#check @FourRows.panel6
#print axioms FourRows.panel6

#check @FourRows.six_decide
#print axioms FourRows.six_decide

#check @FourRows.query6_false
#print axioms FourRows.query6_false

#check @FourRows.probe6_large
#print axioms FourRows.probe6_large

#check @FourRows.probe6_fails
#print axioms FourRows.probe6_fails

#check @FourRows.six_needed
#print axioms FourRows.six_needed

#check @FourRows.three_parameters
#print axioms FourRows.three_parameters

namespace FourRows

theorem test_triangle (X : Mix) (h : ¬ X.Holds 0 8 0 0 0 0) : X.P < X.T := by
  unfold Mix.Holds at h
  linarith

theorem sixth_fails : ¬ sixCliques.Holds 0 8 0 0 0 0 := by
  rw [sixCliques_holds]
  norm_num

end FourRows
#check @FourRows.test_triangle
#print axioms FourRows.test_triangle
#check @FourRows.sixth_fails
#print axioms FourRows.sixth_fails

namespace FourRows

theorem mixed_difference (X : Mix) (hr : X.r = 3) :
    X.P - X.T - X.Z + 6 * X.L = 8 / 3 - 5 * (edges X.graph : ℝ) / 12 +
      ((opposites X.graph : ℝ) + 2 * (mixed X.graph : ℝ) - 4 * (triangles X.graph : ℝ) - (paths X.graph : ℝ)) / 16 := by
  rw [Mix.P_eq, Mix.T_eq, Mix.Z_eq, Mix.L_eq]
  have h : (X.r : ℝ) = 3 := by rw [hr]; norm_num
  rw [h]
  ring

theorem prescribe_six (u : Fin 6 → ℝ) :
    ∃ a b c d e f : ℝ, -a = u 0 ∧ -(a + c) = u 1 ∧ 8 - 3*a - b = u 2 ∧
      4 - 4*a - 4*c - d = u 3 ∧ -e = u 4 ∧
      192 - (96*a + 32*b + 64*c + 16*d + 27*f) = u 5 := by
  let a := -u 0
  let c := -u 1 - a
  let b := 8 - 3*a - u 2
  let d := 4 - 4*a - 4*c - u 3
  exact ⟨a,b,c,d,-u 4,(192 - u 5 - (96*a + 32*b + 64*c + 16*d))/27,
    by unfold a; ring, by unfold c; ring, by unfold b; ring, by unfold d; ring,
    by ring, by ring⟩

end FourRows
#check @FourRows.mixed_difference
#print axioms FourRows.mixed_difference
#check @FourRows.prescribe_six
#print axioms FourRows.prescribe_six
