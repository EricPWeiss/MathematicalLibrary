import MathematicalLibrary.Research.CrossingCostScreening.BBSApplication

/-!
A concrete non-implication witness for the weakening of technology
ordering. This is NOT a witness of Nash equilibrium existence.
-/

open ChadeSwinkels2021 BBSChadeSwinkels

namespace CrossingCostScreening
noncomputable section

def exampleKappa : Fin 2 → ℝ := fun _ => 1

def exampleBeta : Fin 2 → ℝ := fun i => if i = 0 then 3 else 2

theorem exampleKappa_pos (i : Fin 2) : 0 < exampleKappa i := by
  norm_num [exampleKappa]

theorem exampleBeta_gt_one (i : Fin 2) : 1 < exampleBeta i := by
  fin_cases i <;> norm_num [exampleBeta]

theorem exampleBeta_ordered (i j : Fin 2) (hij : i < j) :
    exampleBeta j < exampleBeta i := by
  fin_cases i <;> fin_cases j <;> norm_num [exampleBeta] at *

/-- The weaker technological ordering is genuinely weaker, even
among BBS power-cost primitives. -/
theorem example_strict_weakening :
    PositiveSingleCrossing (bbsPrimitives exampleKappa exampleBeta id (fun _ => 1)) ∧
    ¬ StrictFirmOrdering (bbsPrimitives exampleKappa exampleBeta id (fun _ => 1)) := by
  constructor
  · exact bbs_positiveSingleCrossing _ _ _ _ exampleKappa_pos exampleBeta_ordered
  · exact heterogeneousOrdering_fails exampleKappa exampleBeta id (fun _ => 1)
      (0 : Fin 2) (1 : Fin 2) (by decide)
      (exampleBeta_gt_one 0) (exampleBeta_gt_one 1)
      (exampleKappa_pos 0) (exampleKappa_pos 1)
      (by norm_num [exampleBeta])

end
end CrossingCostScreening

#print axioms CrossingCostScreening.exampleKappa_pos
#print axioms CrossingCostScreening.exampleBeta_gt_one
#print axioms CrossingCostScreening.exampleBeta_ordered
#print axioms CrossingCostScreening.example_strict_weakening
