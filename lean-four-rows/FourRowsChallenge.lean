module

public import ThreeRows.Statement

/-! The theorems of `Check.lean` without proofs, for Comparator. -/

public section

universe u

theorem three_row_identity : ThreeRows.ThreeRowIdentity.{u} := by
  sorry

theorem surplus_condition : ThreeRows.SurplusCondition.{u} := by
  sorry

theorem three_row_bound : ThreeRows.ThreeRowBound.{u} := by
  sorry

theorem three_row_u_plus : ThreeRows.UPlus.{u} 3 2 := by
  sorry

theorem three_row_u : ThreeRows.ThreeRowU.{u} := by
  sorry

theorem full_row_step : ThreeRows.FullRowStep.{u} := by
  sorry

theorem four_row_bound : ThreeRows.FourRowBound.{u} := by
  sorry

theorem four_row_count : ThreeRows.FourRowCount.{u} := by
  sorry
