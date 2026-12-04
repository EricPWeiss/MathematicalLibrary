import MathematicalLibrary.Research.CrossingCostScreening.EquilibriumCases

/-!
# Equilibrium benchmarks and conditional IO obstruction

The identical-technology benchmark is a genuine pure Nash example in
the same exclusive game with uniform tie breaking, but NOT in the
strictly ordered heterogeneous-exponent class. It verifies all
unilateral deviations, not just first-order conditions.

CS (2021), §4.1.5: the standard unconstrained extreme-firm internal
optimality equations for uniform types have virtual types 2θ and
2θ-1 respectively. The second result tests those equations plus
cost efficiency at a common interior boundary for cubic/quadratic
costs. This is a conditional obstruction; these boundary equations
have NOT been derived for our weakened assumptions. It does not
rule out equilibria with binding constraints or tied intervals.
Compilation and axiom audit pending.
-/

open Set MeasureTheory Filter
open ChadeSwinkels2021 BBSChadeSwinkels

namespace CrossingCostScreening
noncomputable section

def identicalKappa : Fin 2 → ℝ := fun _ => 1/2
def identicalBeta : Fin 2 → ℝ := fun _ => 2
def identicalEnvironment : Environment 2 :=
  bbsPrimitives identicalKappa identicalBeta id (fun _ => 1)

theorem identicalCost (i : Fin 2) (q : ℝ) :
    powerCost (identicalKappa i) (identicalBeta i) q = q ^ (2 : ℕ) / 2 := by
  have hb : identicalBeta i = ((2 : ℕ) : ℝ) := by norm_num [identicalBeta]
  rw [powerCost, hb, Real.rpow_natCast]
  norm_num [identicalKappa] <;> ring

/-- Cost-price first-best menu. IC follows from completing the square. -/
def identicalStrategy : Strategy identicalEnvironment :=
  ⟨⟨id, fun θ => θ ^ (2 : ℕ) / 2⟩, by
    constructor
    · intro θ hθ
      exact hθ.1
    · intro θ hθ r hr
      change agentPayoff (bbsPrimitives identicalKappa identicalBeta id (fun _ => 1))
        r θ (r ^ 2 / 2) ≤
        agentPayoff (bbsPrimitives identicalKappa identicalBeta id (fun _ => 1))
          θ θ (θ ^ 2 / 2)
      simp only [buyerPayoff_eq]
      nlinarith only [sq_nonneg (r-θ)]⟩

def identicalProfile : Profile identicalEnvironment := fun _ => identicalStrategy

theorem identical_surplus (i : Fin 2) (θ : ℝ) :
    surplus identicalEnvironment (identicalProfile i).val θ = θ ^ (2 : ℕ) / 2 := by
  change agentPayoff (bbsPrimitives identicalKappa identicalBeta id (fun _ => 1))
    θ θ (θ ^ 2 / 2) = _
  rw [buyerPayoff_eq]
  ring

theorem identical_transactionProfit_zero (i : Fin 2) (θ : ℝ) :
    transactionProfit identicalEnvironment i (identicalProfile i) θ = 0 := by
  change firmPayoff (bbsPrimitives identicalKappa identicalBeta id (fun _ => 1))
    i θ (θ ^ 2 / 2) = 0
  rw [firmPayoff_eq,identicalCost,sub_self]

theorem identical_expectedProfit_zero (i : Fin 2) :
    expectedProfit identicalEnvironment identicalProfile i = 0 := by
  have he : profitIntegrand identicalEnvironment identicalProfile i = fun _ => 0 := by
    funext θ
    change transactionProfit identicalEnvironment i (identicalProfile i) θ *
      winningProbability identicalEnvironment identicalProfile i θ *
        identicalEnvironment.h θ = 0
    rw [identical_transactionProfit_zero,zero_mul,zero_mul]
  rw [expectedProfit,he]
  simp

/-- Pure Nash existence in the symmetric benchmark. Against the
other first-best cost-price menu, winning a type implies that the
deviating contract cannot earn positive profit on that type. -/
theorem identical_nash : IsNash identicalEnvironment identicalProfile := by
  intro i m
  rw [identical_expectedProfit_zero]
  let d := deviate identicalProfile i m
  have hj : ∃ j : Fin 2, j ≠ i := by
    fin_cases i
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
  obtain ⟨j,hji⟩ := hj
  have hnonpos : profitIntegrand identicalEnvironment d i ≤ᵐ[
      volume.restrict (Ioc (0 : ℝ) 1)] (fun _ : ℝ => (0 : ℝ)) := by
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro θ hθ
    change profitIntegrand identicalEnvironment d i θ ≤ 0
    by_cases hw : i ∈ winningFirms identicalEnvironment d θ
    · have hwin := (winning_iff identicalEnvironment d i θ).1 hw j
      change surplus identicalEnvironment (deviate identicalProfile i m j).val θ ≤
        surplus identicalEnvironment (deviate identicalProfile i m i).val θ at hwin
      rw [deviate_other identicalProfile i j m hji,deviate_self,identical_surplus] at hwin
      change θ ^ 2 / 2 ≤ agentPayoff
        (bbsPrimitives identicalKappa identicalBeta id (fun _ => 1))
        (m.val.action θ) θ (m.val.transfer θ) at hwin
      rw [buyerPayoff_eq] at hwin
      have hp : firmPayoff identicalEnvironment i
          (m.val.action θ) (m.val.transfer θ) ≤ 0 := by
        change firmPayoff (bbsPrimitives identicalKappa identicalBeta id (fun _ => 1))
          i (m.val.action θ) (m.val.transfer θ) ≤ 0
        rw [firmPayoff_eq,identicalCost]
        nlinarith only [hwin,sq_nonneg (m.val.action θ - θ)]
      unfold profitIntegrand
      change firmPayoff identicalEnvironment i
        ((deviate identicalProfile i m i).val.action θ)
        ((deviate identicalProfile i m i).val.transfer θ) *
          winningProbability identicalEnvironment d i θ * (1 : ℝ) ≤ 0
      rw [deviate_self,mul_one]
      exact mul_nonpos_of_nonpos_of_nonneg hp
        (winningProbability_nonneg identicalEnvironment d i θ)
    · have hz : winningProbability identicalEnvironment d i θ = 0 := by
        unfold winningProbability
        simp [hw]
      unfold profitIntegrand
      rw [hz,mul_zero,zero_mul]
  change expectedProfit identicalEnvironment d i ≤ 0
  rw [expectedProfit,intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact integral_nonpos_of_ae hnonpos

/-- No common boundary can satisfy both unconstrained extreme-firm
IO equations AND cost efficiency for cubic/quadratic costs.
a,b are the two boundary qualities, c is their positive cost
crossing (k/κ), and x is the market boundary in [0,1].
This checks a proposed candidate structure, not Nash nonexistence. -/
theorem cubic_quadratic_boundary_obstruction
    (κ k a b c x : ℝ)
    (hκ : 0 < κ) (hk : 0 < k) (ha : 0 ≤ a) (hc : 0 < c)
    (hac : a ≤ c) (hcb : c ≤ b) (hx : x ≤ 1)
    (hcross : κ * c = k)
    (hio1 : 3 * κ * a ^ 2 = 2 * x)
    (hio2 : 2 * k * b = 2 * x - 1) : False := by
  have hsq : a ^ 2 ≤ c ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hac) (add_nonneg hc.le ha)
    nlinarith only [hh]
  have hl := mul_le_mul_of_nonneg_left hsq hκ.le
  have hh := mul_le_mul_of_nonneg_left hcb hk.le
  have he : κ * c ^ 2 = k * c := by
    calc
      _ = (κ * c) * c := by ring
      _ = _ := by rw [hcross]
  have hlow : 2 * x ≤ 3 * (κ * c ^ 2) := by
    nlinarith only [hl, hio1]
  have hhigh : 2 * (k * c) ≤ 2 * x - 1 := by
    nlinarith only [hh, hio2]
  rw [he] at hlow
  linarith only [hlow, hhigh, hx]

end
end CrossingCostScreening

#print axioms CrossingCostScreening.identicalCost
#print axioms CrossingCostScreening.identical_surplus
#print axioms CrossingCostScreening.identical_transactionProfit_zero
#print axioms CrossingCostScreening.identical_expectedProfit_zero
#print axioms CrossingCostScreening.identical_nash
#print axioms CrossingCostScreening.cubic_quadratic_boundary_obstruction
