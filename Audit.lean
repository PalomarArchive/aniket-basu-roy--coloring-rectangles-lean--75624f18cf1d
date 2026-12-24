module

public import RectRound
public import Solution

@[expose] public section

open RectRound

#print axioms ColoringRectanglesPaper.fractional
#print axioms ColoringRectanglesPaper.ordinary
#print axioms ColoringRectangles.ordinaryColoring
#print axioms RectRound.indep_iff
#print axioms RectRound.clique_point
#print axioms RectRound.complete
#print axioms RectRound.frac_average
#print axioms RectRound.depth_le_chi
#print axioms RectRound.both_spec
#print axioms RectRound.entropy
#print axioms RectRound.mass_loss
#print axioms RectRound.decrease
#print axioms RectRound.phases
#print axioms RectRound.trajectory
#print axioms RectRound.choose_params
#print axioms RectRound.choose_ratio_rat
#print axioms RectRound.Run.done
#print axioms RectRound.Run.best_colors
#print axioms RectRound.prefix_bound
#print axioms RectRound.horizon_step
#print axioms RectRound.horizon_bound
#print axioms RectRound.explicit_bound
#print axioms RectRound.trial_bound
#print axioms RectRound.explicit_cost_lt
#print axioms RectRound.theorem3
#print axioms RectRound.corollary4
#print axioms RectRound.corollary5
#print axioms RectRound.corollary5_exists
#print axioms RectRound.high_depth
#print axioms RectRound.residual_of_fractional
#print axioms RectRound.theorem3_of_fractional
#print axioms RectRound.corollary4_of_fractional
#print axioms RectRound.integer_theorem3
#print axioms RectRound.integer_corollary5
#print axioms RectRound.FullNatPacking.restrict
#print axioms RectRound.NatPacking.toPacking
#print axioms RectRound.integerWeights_size
#print axioms RectRound.prices_bits
#print axioms RectRound.tariff_bits
#print axioms RectRound.scaled_ratio
#print axioms RectRound.empty_residual
#print axioms RectRound.duplicate_points
#print axioms RectRound.singleton
#print axioms RectRound.corner_contact

#print axioms RectRound.Grid.cube
#print axioms RectRound.LP.exact_rows
#print axioms RectRound.Rates.approximate
#print axioms RectRound.Rates.complementary
#print axioms RectRound.ready
#print axioms RectRound.Rate.light
#print axioms RectRound.Rate.computePalette
#print axioms RectRound.rateColor
#print axioms RectRound.Phase.schedule
#print axioms RectRound.make_schedule
#print axioms RectRound.grundy_bound_nonempty
#print axioms RectRound.grundy_bound
#print axioms RectRound.Slice.label
#print axioms RectRound.Slice.assign
#print axioms RectRound.Slice.rational_assign
#print axioms RectRound.duration_bound
#print axioms RectRound.schedule_coloring
#print axioms RectRound.theorem1_rational
#print axioms RectRound.theorem1
#print axioms RectRound.fractionalBound
#print axioms RectRound.clique_eq_depth
#print axioms RectRound.theorem1_graph
#print axioms RectRound.LP.exists_feasible
#print axioms RectRound.LP.finite_iff
#print axioms RectRound.LP.matrix_size
#print axioms RectRound.LP.exists_basic
#print axioms RectRound.LP.exists_grid
#print axioms RectRound.LP.Feasible.light
#print axioms RectRound.LP.Feasible.compute
#print axioms RectRound.LP.Feasible.colored_grid
#print axioms RectRound.PhaseBits.basic_grid
#print axioms RectRound.PhaseBits.phase_den
#print axioms RectRound.PhaseBits.encoding
#print axioms RectRound.LP.Execution.guarantee
#print axioms RectRound.theorem1_execution
#print axioms RectRound.theorem1_lp
#print axioms RectRound.theorem1_rational_input
#print axioms RectRound.LP.queries_feasible
#print axioms RectRound.LP.has_reliable
#print axioms RectRound.LP.run_success
#print axioms RectRound.LP.run_valid
#print axioms RectRound.LP.actual_classes
#print axioms RectRound.LP.run_guarantee
#print axioms RectRound.LP.query_size
#print axioms RectRound.LP.verified_reduction
#print axioms RectRound.small_residual_cover
#print axioms RectRound.lpResidual_size
#print axioms RectRound.theorem3_exists
#print axioms RectRound.corollary4_exists
#print axioms RectRound.theorem3_packing
#print axioms RectRound.corollary4_packing

set_option pp.funBinderTypes true
#print RectRound.Proper
#print RectRound.Cover
#print RectRound.Packing
#print RectRound.Residual
#print RectRound.FractionalBound
#check RectRound.decrease
#check RectRound.prefix_bound
#check RectRound.theorem3
#check RectRound.corollary4
#check RectRound.corollary5
#check RectRound.theorem3_of_fractional
#check RectRound.corollary4_of_fractional
#check RectRound.corollary5_exists
#check RectRound.high_depth
#check RectRound.prices_bits
#check RectRound.tariff_bits

#print RectRound.RationalColoring
#print RectRound.LP.Valid
#print RectRound.LP.Reliable
#print RectRound.LP.Answer.OK
#check RectRound.duration_bound
#check RectRound.theorem1_graph
#check RectRound.theorem1_rational
#check RectRound.theorem1_lp
#check RectRound.LP.verified_reduction
#check RectRound.theorem3_exists
#check RectRound.corollary4_exists
#check RectRound.theorem3_packing
#check RectRound.corollary4_packing
