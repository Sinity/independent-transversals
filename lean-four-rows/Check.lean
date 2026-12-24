module

public import ThreeRows.Step

/-!
# What is proved

The statements are explained in `ThreeRows/Statement.lean`, which uses Mathlib only.
-/

public section

universe u

theorem three_row_identity : ThreeRows.ThreeRowIdentity.{u} := ThreeRows.threeRowIdentity

theorem surplus_condition : ThreeRows.SurplusCondition.{u} := ThreeRows.surplusCondition

theorem three_row_bound : ThreeRows.ThreeRowBound.{u} := ThreeRows.threeRowBound

theorem three_row_u_plus : ThreeRows.UPlus.{u} 3 2 := ThreeRows.uPlus_three

theorem three_row_u : ThreeRows.ThreeRowU.{u} := ThreeRows.threeRowU

theorem full_row_step : ThreeRows.FullRowStep.{u} := ThreeRows.fullRowStep

theorem four_row_bound : ThreeRows.FourRowBound.{u} := ThreeRows.fourRowBound

theorem four_row_count : ThreeRows.FourRowCount.{u} := ThreeRows.fourRowCount

#print axioms three_row_identity
#print axioms surplus_condition
#print axioms three_row_bound
#print axioms three_row_u_plus
#print axioms three_row_u
#print axioms full_row_step
#print axioms four_row_bound
#print axioms four_row_count
