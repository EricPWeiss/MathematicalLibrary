import MathematicalLibrary.Compatibility.BBS_ChadeSwinkels.InitialBatch
import MathematicalLibrary.Research.CrossingCostScreening.Examples

/-!
# Crossing-cost screening: combined replication and extension build target

Verified base: fc6f490 (33 new CS/bridge audits, successful local build).
The new proofs are compiler-unverified until the researcher builds this
target. All new public theorem declarations carry individual axiom audits.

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

The economic extension is a necessary equilibrium property in the exclusive
game, not an existence/uniqueness result or a multi-homing equilibrium.
-/
