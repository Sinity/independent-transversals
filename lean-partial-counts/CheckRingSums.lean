import Weight
import Weight.FinalCorollaries
import Weight.Endpoint
import Total.EveryRow
import Worst

/-! # The ring minimizes weighted sums
Definitions, statements and axiom dependencies for the hard-conflict results.
The joint estimate supplies the earlier loss required by the transfer.
-/

#print IsSystem
#print IsRing
#print IsChoice
#print Neutral.size
#print Weight.graphCount
#print Neutral.root
#print weight
#print count
#print Neutral.Below
#print Neutral.occupancy
#print Worst.rowValues
#print Worst.Sol
#print Worst.positiveValues
#print Worst.useAt
#print Worst.frac
#print Worst.Crossing
#print Worst.finiteValue
#print Worst.best
#print Worst.worstValue
#print Neutral.Z
#print Neutral.ringZ
#print Neutral.nbr
#print Neutral.mark
#print Weight.pairs
#print Weight.splitMass
#print Weight.spareMass
#print Weight.defect
#print Weight.ell
#print Weight.Final.Inputs
#print Weight.Final.Bounds
#print Weight.Final.Budget
#print Weight.Final.Child
#print Weight.Final.FloorCase
#print Weight.Final.Control
#print Weight.Final.rho
#print Weight.Final.cap
#print Weight.Final.totalCap
#print Weight.Final.source
#print Weight.Final.charge
#print Weight.Final.ref
#print Weight.Final.f
#print Weight.FreeProduct.avoidance
#print Weight.ratio
#print Neutral.ringOcc
#print Weight.act
#print Weight.LossOn
#print Weight.Final.Range

/-! ## Row probabilities, threshold and equality -/

#check @CheckFree.count_eq_count
#print axioms CheckFree.count_eq_count
#check @FreeLabel.count_pos
#print axioms FreeLabel.count_pos
#check @Neutral.Z_pos
#print axioms Neutral.Z_pos
#check @Worst.worst_row
#print axioms Worst.worst_row
#check @Worst.jump
#print axioms Worst.jump
#check @Worst.avoid
#print axioms Worst.avoid
#check @Worst.lt_occupancy
#print axioms Worst.lt_occupancy
#check @Worst.le_of_lowerBound
#print axioms Worst.le_of_lowerBound
#check @Worst.exists_greatest
#print axioms Worst.exists_greatest
#check @Total.Row.row_ring_eq_iff
#print axioms Total.Row.row_ring_eq_iff
#check @Total.Row.row_ring_lt
#print axioms Total.Row.row_ring_lt
#check @Total.Row.partial_transversals_row_eq_iff
#print axioms Total.Row.partial_transversals_row_eq_iff
#check @Total.Row.spread
#print axioms Total.Row.spread
#check @Total.Row.trace
#print axioms Total.Row.trace
#check @Total.Row.cycle
#print axioms Total.Row.cycle
#check @Total.Row.occupancy_of_ringLike
#print axioms Total.Row.occupancy_of_ringLike
#check @Worst.positiveValues_eq
#print axioms Worst.positiveValues_eq
#check @Worst.Support.occupancy_eq_support
#print axioms Worst.Support.occupancy_eq_support
#check @Worst.useAt_eq
#print axioms Worst.useAt_eq
#check @Worst.crossing_exists
#print axioms Worst.crossing_exists
#check @Worst.frac_spec
#print axioms Worst.frac_spec
#check @Worst.endpoint
#print axioms Worst.endpoint
#check @Worst.worst_row_all
#print axioms Worst.worst_row_all
#check @Worst.one_jump
#print axioms Worst.one_jump
#check @Worst.every_row
#print axioms Worst.every_row
#check @Worst.every_row_iff
#print axioms Worst.every_row_iff
#check @Worst.above_fails
#print axioms Worst.above_fails
#check @Worst.ring_attains
#print axioms Worst.ring_attains
#check @Worst.single_row
#print axioms Worst.single_row
#check @Worst.finite_eq
#print axioms Worst.finite_eq
#check @Neutral.ringOcc_le
#print axioms Neutral.ringOcc_le
#check @Neutral.occupancy_iff
#print axioms Neutral.occupancy_iff
#check @Total.Row.deletion_eq
#print axioms Total.Row.deletion_eq
#check @Total.Row.states
#print axioms Total.Row.states
#check @Neutral.graph_ring
#print axioms Neutral.graph_ring
#check @Worst.Support.count_eq
#print axioms Worst.Support.count_eq
#check @Worst.Support.system
#print axioms Worst.Support.system

/-! ## Totals through 9/2 and scaling -/

#check @Weight.total_ring_le
#print axioms Weight.total_ring_le
#check @Weight.total_ring_eq_iff
#print axioms Weight.total_ring_eq_iff
#check @Weight.graph_ring_le
#print axioms Weight.graph_ring_le
#check @Weight.ringZ_mul_exp_le
#print axioms Weight.ringZ_mul_exp_le
#check @Weight.crude
#print axioms Weight.crude
#check @Weight.err_step
#print axioms Weight.err_step
#check @Weight.split_avoid
#print axioms Weight.split_avoid
#check @Weight.restore
#print axioms Weight.restore
#check @Weight.sum_marks_defect
#print axioms Weight.sum_marks_defect
#check @Weight.of_gain_loss
#print axioms Weight.of_gain_loss
#check @Weight.transfer_half
#print axioms Weight.transfer_half
#check @Weight.ell_spec
#print axioms Weight.ell_spec
#check @Weight.ring_scale
#print axioms Weight.ring_scale
#check @Weight.count_scale
#print axioms Weight.count_scale
#check @Weight.hard_bound
#print axioms Weight.hard_bound
#check @Weight.hard_stability
#print axioms Weight.hard_stability
#check @Weight.ringZ_le_Z
#print axioms Weight.ringZ_le_Z
#check @Weight.eq_at_two
#print axioms Weight.eq_at_two
#check @Weight.ratio_half
#print axioms Weight.ratio_half
#check @Weight.ratio_gain
#print axioms Weight.ratio_gain
#check @Weight.ratio_ge
#print axioms Weight.ratio_ge
#check @Weight.small
#print axioms Weight.small
#check @Weight.LossOn.trans
#print axioms Weight.LossOn.trans
#check @Weight.LossOn.of_mono
#print axioms Weight.LossOn.of_mono
#check @Weight.LossOn.of_cell
#print axioms Weight.LossOn.of_cell
#check @Weight.LossOn.transfer
#print axioms Weight.LossOn.transfer
#check @Weight.hard_le
#print axioms Weight.hard_le
#check @Weight.act_range
#print axioms Weight.act_range
#check @CheckFree.isSystem_of_graph
#print axioms CheckFree.isSystem_of_graph

/-! ## Gain at activity two -/

#check @Weight.Sharp.slope_ge
#print axioms Weight.Sharp.slope_ge
#check @Weight.Sharp.price_le
#print axioms Weight.Sharp.price_le
#check @Weight.Sharp.row_fraction
#print axioms Weight.Sharp.row_fraction
#check @Weight.Sharp.geometric
#print axioms Weight.Sharp.geometric
#check @Weight.Sharp.N_pos
#print axioms Weight.Sharp.N_pos
#check @Weight.Sharp.splitPoly_pos
#print axioms Weight.Sharp.splitPoly_pos
#check @Weight.Sharp.slack_cert
#print axioms Weight.Sharp.slack_cert
#check @Weight.Sharp.spare_cert
#print axioms Weight.Sharp.spare_cert
#check @Weight.Sharp.pair_cert
#print axioms Weight.Sharp.pair_cert
#check @Weight.Sharp.price_pos
#print axioms Weight.Sharp.price_pos
#check @Weight.Sharp.centre_pos
#print axioms Weight.Sharp.centre_pos
#check @Weight.Sharp.tip_pos
#print axioms Weight.Sharp.tip_pos
#check @Weight.Sharp.combined_pos
#print axioms Weight.Sharp.combined_pos
#check @Weight.Sharp.base_pos
#print axioms Weight.Sharp.base_pos
#check @Weight.Sharp.spare_eq
#print axioms Weight.Sharp.spare_eq
#check @Weight.Sharp.spare_pos
#print axioms Weight.Sharp.spare_pos
#check @Weight.Sharp.combined_eq
#print axioms Weight.Sharp.combined_eq
#check @Weight.Sharp.base_eq
#print axioms Weight.Sharp.base_eq
#check @Weight.Sharp.spare_rate
#print axioms Weight.Sharp.spare_rate
#check @Weight.Sharp.pair_rate
#print axioms Weight.Sharp.pair_rate
#check @Weight.Sharp.spare_deriv
#print axioms Weight.Sharp.spare_deriv
#check @Weight.Sharp.pair_deriv
#print axioms Weight.Sharp.pair_deriv
#check @Weight.Sharp.primitive_half
#print axioms Weight.Sharp.primitive_half
#check @Weight.Sharp.integrate
#print axioms Weight.Sharp.integrate
#check @Weight.Sharp.score_eq
#print axioms Weight.Sharp.score_eq
#check @Weight.Sharp.score_le_one
#print axioms Weight.Sharp.score_le_one
#check @Weight.Sharp.score_zero
#print axioms Weight.Sharp.score_zero
#check @Weight.Sharp.picked_update
#print axioms Weight.Sharp.picked_update
#check @Weight.Sharp.total_sum_plain
#print axioms Weight.Sharp.total_sum_plain
#check @Weight.Sharp.total_picked_le
#print axioms Weight.Sharp.total_picked_le
#check @Weight.Sharp.total_score_le
#print axioms Weight.Sharp.total_score_le
#check @Weight.Sharp.total_pair_ge
#print axioms Weight.Sharp.total_pair_ge
#check @Weight.Sharp.inside_stage
#print axioms Weight.Sharp.inside_stage
#check @Weight.Sharp.union_bound
#print axioms Weight.Sharp.union_bound
#check @Weight.Sharp.hit_open
#print axioms Weight.Sharp.hit_open
#check @Weight.Sharp.inside_eq
#print axioms Weight.Sharp.inside_eq
#check @Weight.Sharp.load_eq
#print axioms Weight.Sharp.load_eq
#check @Weight.Sharp.stage_partial
#print axioms Weight.Sharp.stage_partial
#check @Weight.Sharp.count_le_stage
#print axioms Weight.Sharp.count_le_stage
#check @Weight.Sharp.stage_step
#print axioms Weight.Sharp.stage_step
#check @Weight.Sharp.open_stage
#print axioms Weight.Sharp.open_stage
#check @Weight.Sharp.restore_rows
#print axioms Weight.Sharp.restore_rows
#check @Weight.Sharp.restore_ends
#print axioms Weight.Sharp.restore_ends
#check @Weight.Sharp.splitPoly_le
#print axioms Weight.Sharp.splitPoly_le
#check @Weight.Sharp.first_tail
#print axioms Weight.Sharp.first_tail
#check @Weight.Sharp.avoid_split
#print axioms Weight.Sharp.avoid_split
#check @Weight.Sharp.avoid_both
#print axioms Weight.Sharp.avoid_both
#check @Weight.Sharp.occupancy_of
#print axioms Weight.Sharp.occupancy_of
#check @Weight.Sharp.occ_gain
#print axioms Weight.Sharp.occ_gain
#check @Weight.ratio_sharp_gain_strong
#print axioms Weight.ratio_sharp_gain_strong
#check @Weight.ratio_sharp_gain
#print axioms Weight.ratio_sharp_gain
#check @Weight.sharp_gain_at_two
#print axioms Weight.sharp_gain_at_two

/-! ## Products after freeing marks -/

#check @Weight.FreeProduct.price_zero
#print axioms Weight.FreeProduct.price_zero
#check @Weight.FreeProduct.price_eq
#print axioms Weight.FreeProduct.price_eq
#check @Weight.FreeProduct.fold_Q
#print axioms Weight.FreeProduct.fold_Q
#check @Weight.FreeProduct.Q_pos
#print axioms Weight.FreeProduct.Q_pos
#check @Weight.FreeProduct.pool_const
#print axioms Weight.FreeProduct.pool_const
#check @Weight.FreeProduct.pool_mono
#print axioms Weight.FreeProduct.pool_mono
#check @Weight.FreeProduct.pool_sub
#print axioms Weight.FreeProduct.pool_sub
#check @Weight.FreeProduct.pool_vacant
#print axioms Weight.FreeProduct.pool_vacant
#check @Weight.FreeProduct.pool_X
#print axioms Weight.FreeProduct.pool_X
#check @Weight.FreeProduct.pool_X_le
#print axioms Weight.FreeProduct.pool_X_le
#check @Weight.FreeProduct.Q_row
#print axioms Weight.FreeProduct.Q_row
#check @Weight.FreeProduct.Row.of_sum
#print axioms Weight.FreeProduct.Row.of_sum
#check @Weight.FreeProduct.W_eq
#print axioms Weight.FreeProduct.W_eq
#check @Weight.FreeProduct.W_lower
#print axioms Weight.FreeProduct.W_lower
#check @Weight.FreeProduct.avoid_prod
#print axioms Weight.FreeProduct.avoid_prod
#check @Weight.FreeProduct.pool_avoid
#print axioms Weight.FreeProduct.pool_avoid
#check @Weight.FreeProduct.pool_avoid_all
#print axioms Weight.FreeProduct.pool_avoid_all
#check @Weight.FreeProduct.pool_exp
#print axioms Weight.FreeProduct.pool_exp
#check @Weight.FreeProduct.exp_le_partialY
#print axioms Weight.FreeProduct.exp_le_partialY
#check @Weight.free_product
#print axioms Weight.free_product
#check @Weight.FreeProduct.pool_W
#print axioms Weight.FreeProduct.pool_W
#check @Weight.FreeProduct.alpha_le_pool_W
#print axioms Weight.FreeProduct.alpha_le_pool_W
#check @Weight.FreeProduct.X_le_sum
#print axioms Weight.FreeProduct.X_le_sum
#check @Weight.FreeProduct.X_le_mass
#print axioms Weight.FreeProduct.X_le_mass
#check @Weight.FreeProduct.log_sum_le
#print axioms Weight.FreeProduct.log_sum_le
#check @Weight.FreeProduct.mixed
#print axioms Weight.FreeProduct.mixed
#check @Weight.free_product_dominant
#print axioms Weight.free_product_dominant
#check @Weight.FreeProduct.descend
#print axioms Weight.FreeProduct.descend
#check @Weight.FreeProduct.diffuse
#print axioms Weight.FreeProduct.diffuse
#check @Weight.FreeProduct.dominant
#print axioms Weight.FreeProduct.dominant
#check @Weight.FreeProduct.Y_eq_Q_of_zero
#print axioms Weight.FreeProduct.Y_eq_Q_of_zero
#check @Weight.FreeProduct.Y_single
#print axioms Weight.FreeProduct.Y_single
#check @Weight.FreeProduct.unit_bucket
#print axioms Weight.FreeProduct.unit_bucket
#check @Weight.FreeProduct.partialY_eq_count
#print axioms Weight.FreeProduct.partialY_eq_count
#check @Weight.FreeProduct.partialY_single
#print axioms Weight.FreeProduct.partialY_single
#check @Weight.FreeProduct.row_iff
#print axioms Weight.FreeProduct.row_iff
#check @Weight.FreeProduct.Row.zero
#print axioms Weight.FreeProduct.Row.zero
#check @Weight.FreeProduct.Y_le_count
#print axioms Weight.FreeProduct.Y_le_count
#check @Weight.FreeProduct.avoidance_zero
#print axioms Weight.FreeProduct.avoidance_zero
#check @Weight.FreeProduct.rows_of_marginals
#print axioms Weight.FreeProduct.rows_of_marginals
#check @Weight.FreeProduct.diffuse_of_marginals
#print axioms Weight.FreeProduct.diffuse_of_marginals
#check @Weight.FreeProduct.dominant_of_marginals
#print axioms Weight.FreeProduct.dominant_of_marginals

/-! ## Scalar inequalities -/

#check @Weight.FreeScalar.price_floor
#print axioms Weight.FreeScalar.price_floor
#check @Weight.FreeScalar.exp_floor
#print axioms Weight.FreeScalar.exp_floor
#check @Weight.FreeScalar.log_saving
#print axioms Weight.FreeScalar.log_saving
#check @Weight.FreeScalar.price_secondary
#print axioms Weight.FreeScalar.price_secondary
#check @Weight.FreeScalar.price_diffuse
#print axioms Weight.FreeScalar.price_diffuse
#check @Weight.FreeScalar.diffuse
#print axioms Weight.FreeScalar.diffuse
#check @Weight.FreeScalar.dominant
#print axioms Weight.FreeScalar.dominant
#check @Weight.FreeScalar.Box.late1
#print axioms Weight.FreeScalar.Box.late1
#check @Weight.FreeScalar.lift_interval
#print axioms Weight.FreeScalar.lift_interval
#check @Weight.FreeScalar.unit_propagation
#print axioms Weight.FreeScalar.unit_propagation
#check @Weight.FreeScalar.log_slope
#print axioms Weight.FreeScalar.log_slope

/-! ## Loss and unconditional totals through 4.56632 -/

#check @Weight.Final.range_act
#print axioms Weight.Final.range_act
#check @Weight.Final.mean
#print axioms Weight.Final.mean
#check @Weight.Final.floor_step
#print axioms Weight.Final.floor_step
#check @Weight.Final.charge_step
#print axioms Weight.Final.charge_step
#check @Weight.Final.Range.budget
#print axioms Weight.Final.Range.budget
#check @Weight.Final.Range.cap_le
#print axioms Weight.Final.Range.cap_le
#check @Weight.Final.control_one
#print axioms Weight.Final.control_one
#check @Weight.Final.Control.row
#print axioms Weight.Final.Control.row
#check @Weight.Final.Control.rows
#print axioms Weight.Final.Control.rows
#check @Weight.Final.Control.step
#print axioms Weight.Final.Control.step
#check @Weight.Final.source_mass
#print axioms Weight.Final.source_mass
#check @Weight.Final.sum_step
#print axioms Weight.Final.sum_step
#check @Weight.Final.induction_bound
#print axioms Weight.Final.induction_bound
#check @Weight.Final.Control.counts
#print axioms Weight.Final.Control.counts
#check @Weight.final_err
#print axioms Weight.final_err
#check @Weight.Final.Control.row_ratio
#print axioms Weight.Final.Control.row_ratio
#check @Weight.occ_final
#print axioms Weight.occ_final
#check @Weight.deriv_final
#print axioms Weight.deriv_final
#check @Weight.ratio_final
#print axioms Weight.ratio_final
#check @Weight.final_loss
#print axioms Weight.final_loss
#check @Weight.pre_loss
#print axioms Weight.pre_loss
#check @Weight.final_transfer
#print axioms Weight.final_transfer
#check @Weight.final_4562
#print axioms Weight.final_4562
#check @Weight.total_final_le
#print axioms Weight.total_final_le
#check @Weight.Final.inputs
#print axioms Weight.Final.inputs
#check @Weight.final_456632
#print axioms Weight.final_456632
#check @Weight.total_final_eq_iff
#print axioms Weight.total_final_eq_iff
#check @Weight.hard_final_le
#print axioms Weight.hard_final_le
#check @Weight.hard_final_eq_iff
#print axioms Weight.hard_final_eq_iff
#check @Weight.graph_final_le
#print axioms Weight.graph_final_le

/-! ## Graph polynomial and vacancy normalization -/

#check @Weight.graph_series
#print axioms Weight.graph_series
#check @Weight.graph_final_by_size
#print axioms Weight.graph_final_by_size
#check @Weight.vacancy_final
#print axioms Weight.vacancy_final
#check @Weight.graph_vacancy_scale
#print axioms Weight.graph_vacancy_scale
#check @Weight.graph_vacancy_final
#print axioms Weight.graph_vacancy_final

/-! ## Transfer and hard endpoint through 6300/1369 -/

#check @Weight.final_46
#print axioms Weight.final_46

#check @Weight.graph_pair_by_size
#print axioms Weight.graph_pair_by_size
#check @Weight.vacancy_root
#print axioms Weight.vacancy_root
#check @Weight.vacancy_pair
#print axioms Weight.vacancy_pair
#check @Weight.graph_vacancy_pair
#print axioms Weight.graph_vacancy_pair

open Neutral Weight
#print IsSystem
#print IsRing
#print Neutral.Z
#print Neutral.ringZ
#print Weight.defect
#print Weight.splitMass
#print Weight.spareMass
#print Weight.LossOn
#print Weight.Pair.Step
#print Weight.Pair.Cell
#print Weight.Pair.CellStep

-- Check the previously conditional interface verbatim.
example {R : Type} {L : R → Type} [Fintype R] [∀ i, Fintype (L i)]
    {G : SimpleGraph (Σ i, L i)} {μ : (Σ i, L i) → ℝ}
    (hG : IsSystem G μ) (hn : 3 ≤ Fintype.card R) {t : ℝ}
    (ht : 2 ≤ t) (hu : t ≤ 6300/1369) :
    ringZ (Fintype.card R) t * Real.exp
      (10951591/150000000 * spareMass G μ + 76044179/403200000000 * splitMass G μ) ≤ Z G μ t ∧
    (Z G μ t = ringZ (Fintype.card R) t ↔
      ∃ p : ZMod (Fintype.card R) → R, Function.Bijective p ∧ IsRing G μ p) :=
  final_46 hG hn (pair_input hG hn) ht hu

example : act (1/2) = 2 ∧ act (63/100) = 6300/1369 ∧ (4.6 : ℝ) < 6300/1369 := by
  norm_num [act]

example : (5897398153 : ℝ)/1000000000000 < 59/10000 ∧
    (73:ℝ)/1000 < 109703715541/1500000000000 ∧
    (25:ℝ)/100000 < 63303277319/252000000000000 := by norm_num

#check @Neutral.third_coeff
#print axioms Neutral.third_coeff
#check @Weight.Pair.mean_min
#print axioms Weight.Pair.mean_min
#check @Weight.Pair.charge
#print axioms Weight.Pair.charge
#check @Weight.Pair.close
#print axioms Weight.Pair.close
#check @Weight.Pair.coeff_min
#print axioms Weight.Pair.coeff_min
#check @Weight.Pair.loss_poly
#print axioms Weight.Pair.loss_poly
#check @Weight.Pair.err_step
#print axioms Weight.Pair.err_step
#check @Weight.Pair.errs
#print axioms Weight.Pair.errs
#check @Weight.Pair.occ_loss
#print axioms Weight.Pair.occ_loss
#check @Weight.Pair.Cell.loss
#print axioms Weight.Pair.Cell.loss
#check @Weight.Pair.of_cell
#print axioms Weight.Pair.of_cell
#check @Weight.Pair.box1
#print axioms Weight.Pair.box1
#check @Weight.Pair.box30
#print axioms Weight.Pair.box30
#check @Weight.pair_loss
#print axioms Weight.pair_loss
#check @Weight.pair_input
#print axioms Weight.pair_input
#check @Weight.final_63
#print axioms Weight.final_63
#check @Weight.total_pair_le
#print axioms Weight.total_pair_le
#check @Weight.total_pair_eq_iff
#print axioms Weight.total_pair_eq_iff
#check @Weight.hard_pair_le
#print axioms Weight.hard_pair_le
#check @Weight.hard_pair_eq_iff
#print axioms Weight.hard_pair_eq_iff
#check @Weight.graph_pair_le
#print axioms Weight.graph_pair_le
