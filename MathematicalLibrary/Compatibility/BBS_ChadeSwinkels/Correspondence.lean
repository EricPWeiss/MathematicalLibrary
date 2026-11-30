import MathematicalLibrary.Papers.ChadeSwinkels2021.Assumptions
import MathematicalLibrary.Papers.ChadeSwinkels2021.IncentiveCompatibility
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.SingleModelCostLemmas

/-!
# BRIDGE — BBS2026 Lemmas 2–3 and CS2021 Section 3
This is a correspondence of scalar payoff and cost primitives, not
a claim that the two games coincide. In particular, exclusive trade
and the treatment of the outside option are independent institutions.
H and h are supplied as parameters, not inferred from BBS aggregation.
-/

namespace BBSChadeSwinkels
noncomputable section

open ChadeSwinkels2021
open BBS2026.Proposition5Replication

def powerCost (κ β q : ℝ) : ℝ := κ * q ^ β

/-- Identify the scalar BBS cost with a power function. -/
theorem qualityCost_eq_powerCost (δ κ q : ℝ) :
    qualityCost δ κ q = powerCost κ (1 / δ) q := rfl

def bbsPrimitives {N : ℕ} (κ β : Fin N → ℝ) (H h : ℝ → ℝ) :
    Environment N where
  U := fun _ => 0
  V := fun n a => -powerCost (κ n) (β n) a
  H := H
  h := h

theorem buyerPayoff_eq {N : ℕ} (κ β : Fin N → ℝ) (H h : ℝ → ℝ)
    (Q θ t : ℝ) :
    agentPayoff (bbsPrimitives κ β H h) Q θ t = θ * Q - t := by
  simp [agentPayoff, agentValue, bbsPrimitives]

theorem firmPayoff_eq {N : ℕ} (κ β : Fin N → ℝ) (H h : ℝ → ℝ)
    (n : Fin N) (Q t : ℝ) :
    firmPayoff (bbsPrimitives κ β H h) n Q t = t - powerCost (κ n) (β n) Q := by
  unfold firmPayoff bbsPrimitives
  ring

theorem combinedValue_eq {N : ℕ} (κ β : Fin N → ℝ) (H h : ℝ → ℝ)
    (n : Fin N) (Q : ℝ) :
    combinedValue (bbsPrimitives κ β H h) n Q = -powerCost (κ n) (β n) Q := by
  simp [combinedValue, bbsPrimitives]

end
end BBSChadeSwinkels

#print axioms BBSChadeSwinkels.qualityCost_eq_powerCost
#print axioms BBSChadeSwinkels.buyerPayoff_eq
#print axioms BBSChadeSwinkels.firmPayoff_eq
#print axioms BBSChadeSwinkels.combinedValue_eq
