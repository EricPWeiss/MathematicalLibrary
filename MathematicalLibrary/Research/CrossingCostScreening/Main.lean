import MathematicalLibrary.Compatibility.BBS_ChadeSwinkels.InitialBatch
import MathematicalLibrary.Compatibility.BBS_ChadeSwinkels.ScalarTypeBridge
import MathematicalLibrary.Research.CrossingCostScreening.EquilibriumBenchmarks

/-!
# Crossing-cost screening: combined replication and extension build target

The original crossing-cost sorting extension previously built locally
with all 22 reported extension theorem audits clean (9090 build jobs).
The new scalar bridge, convexification and equilibrium case modules
await compilation.
All new public theorem declarations carry individual axiom audits.

Main results:
* ChadeSwinkels2021.profitIntegrable_of_continuous
* ChadeSwinkels2021.bestResponse_positiveProfits
* ChadeSwinkels2021.nash_noPoachingAE
* CrossingCostScreening.nash_sorting_up_to_equal_actions
* CrossingCostScreening.bbs_nash_sorting
* CrossingCostScreening.reversed_assignments_at_crossing
* CrossingCostScreening.bbs_profit_bound
* CrossingCostScreening.bbs_nash_positiveProfit_sorting
* CrossingCostScreening.example_strict_weakening
* BBSChadeSwinkels.common_scalar_netPayoff
* BBSChadeSwinkels.scalarTypeLaw_supported
* BBSChadeSwinkels.aggregateType_constantBuyer
* CrossingCostScreening.midpoint_welfare_loss
* CrossingCostScreening.midpoint_gap_positiveProfit
* CrossingCostScreening.zeroIndustryProfit_costSupport
* CrossingCostScreening.gapProfile_not_nash
* CrossingCostScreening.interval_relevance_positiveProfit
* CrossingCostScreening.two_nash_both_positive
* CrossingCostScreening.identical_nash (benchmark only)
* CrossingCostScreening.cubic_quadratic_boundary_obstruction (conditional)

The economic extension is a necessary equilibrium property in the exclusive
game, not an existence/uniqueness result or a multi-homing equilibrium.
-/
