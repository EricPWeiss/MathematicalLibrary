
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.AggregationLemmas

/-!
# Module 06: Allocation Lemmas

Bergemann, Bonatti and Smolin (2026).
Menu Pricing of Large Language Models.
arXiv:2502.07736v2.

Sources:
- Section 3, Equation (8), p. 9.
- Proposition 2, p. 10.
- Appendix A, pp. 32–33.

This module constructs the proportional allocation
and establishes its feasibility.

No optimality assumption is imposed.
-/

open MeasureTheory

namespace BBS2026

noncomputable section

/-! ## Normalized Allocation Weights -/

/-- Normalized task weight.

    alpha(i) = w(i)^p / M(w).

    Normalization requires a positive type moment.
-/
def normalizedWeight
    (w : BuyerType)
    (σ : ℝ)
    (i : ℝ) : ℝ :=
  Real.rpow (taskValue w i)
    (aggregationExponent σ) /
    typeMoment w σ

/-- BBS2026-AUX15:
    Normalized allocation weights are nonnegative.
-/
theorem normalizedWeight_nonneg
    (w : BuyerType)
    (σ : ℝ)
    (i : ℝ) :
    0 ≤ normalizedWeight w σ i := by
  unfold normalizedWeight
  exact div_nonneg
    (transformedType_nonneg w σ i)
    (typeMoment_nonneg w σ)

/-- BBS2026-AUX16:
    Normalized allocation weights are integrable.

    Dependencies:
    - AUX12: Integrability of transformed valuations
-/
theorem normalizedWeight_integrable
    (w : BuyerType)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hw : MeasurableBuyer w) :
    Integrable (normalizedWeight w σ)
      taskMeasure := by
  unfold normalizedWeight
  exact
    (transformedType_integrable w σ hσ hw).div_const
      (typeMoment w σ)

/-- BBS2026-AUX17:
    Normalized allocation weights integrate to one
    whenever the type moment is strictly positive.
-/
theorem normalizedWeight_integral
    (w : BuyerType)
    (σ : ℝ)
    (hM : 0 < typeMoment w σ) :
    (∫ i, normalizedWeight w σ i ∂taskMeasure) =
      1 := by
  unfold normalizedWeight
  rw [integral_div]
  change typeMoment w σ / typeMoment w σ = 1
  exact div_self (ne_of_gt hM)

/-! ## Candidate Proportional Allocation -/

/-- Candidate allocation for Proposition 2.

    x*(i) = alpha(i) X.

    Economic feasibility is established below
    under the positive-type-moment condition.
-/
def proportionalAllocation {J : ℕ}
    (w : BuyerType)
    (σ : ℝ)
    (X : TokenVector J) :
    InferenceAllocation J :=
  fun i =>
    scaleTokens
      (normalizedWeight w σ i.val)
      (normalizedWeight_nonneg w σ i.val)
      X

/-- Coordinate representation of the candidate
    allocation on the ambient real line.

    Outside [0,1], both sides are zero.
-/
theorem taskTokens_proportional_coord {J : ℕ}
    (w : BuyerType)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (X : TokenVector J)
    (i : ℝ)
    (j : Fin J) :
    (taskTokens
      (proportionalAllocation w σ X) i).val j =
      normalizedWeight w σ i * X.val j := by
  by_cases hi : 0 ≤ i ∧ i ≤ 1
  · simp only [taskTokens, dif_pos hi,
      proportionalAllocation, scaleTokens]
  · have hp := aggregationExponent_pos σ hσ
    have hz :
        Real.rpow (0 : ℝ)
          (aggregationExponent σ) = 0 := by
      simpa only [Real.rpow_eq_pow] using
        (Real.zero_rpow (ne_of_gt hp))
    simp only [taskTokens, dif_neg hi,
      zeroTokens, normalizedWeight, taskValue,
      hz, zero_div, zero_mul]

/-! ## Integrability of Candidate Allocation -/

/-- BBS2026-AUX18:
    Every coordinate of the proportional
    allocation is integrable.

    Dependencies:
    - AUX16: Integrable normalized weights
    - Coordinate representation
-/
theorem proportionalAllocation_integrable {J : ℕ}
    (w : BuyerType)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hw : MeasurableBuyer w)
    (X : TokenVector J) :
    IntegrableAllocation
      (proportionalAllocation w σ X) := by
  intro j
  simp_rw [taskTokens_proportional_coord
    w σ hσ X]
  exact
    (normalizedWeight_integrable w σ hσ hw).mul_const
      (X.val j)

/-! ## Exact Budget Exhaustion -/

/-- BBS2026-AUX19:
    The proportional allocation exhausts
    every inference-token budget exactly.

    Dependencies:
    - AUX17: Normalization
    - Coordinate representation
-/
theorem proportionalAllocation_totalInference
    {J : ℕ}
    (w : BuyerType)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hM : 0 < typeMoment w σ)
    (X : TokenVector J)
    (j : Fin J) :
    totalInference
      (proportionalAllocation w σ X) j =
      X.val j := by
  unfold totalInference
  simp_rw [taskTokens_proportional_coord
    w σ hσ X]
  rw [integral_mul_const,
    normalizedWeight_integral w σ hM,
    one_mul]

/-- BBS2026-AUX20:
    The proportional allocation is budget feasible.

    Dependencies:
    - AUX18: Coordinate integrability
    - AUX19: Exact budget exhaustion

    This establishes feasibility, not optimality.
-/
theorem proportionalAllocation_budgetFeasible
    {J : ℕ}
    (w : BuyerType)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hw : MeasurableBuyer w)
    (hM : 0 < typeMoment w σ)
    (X : TokenVector J) :
    BudgetFeasible
      (proportionalAllocation w σ X) X := by
  constructor
  · exact proportionalAllocation_integrable
      w σ hσ hw X
  · intro j
    exact proportionalAllocation_totalInference
      w σ hσ hM X j

end

end BBS2026

-- Definition and theorem verification

#check BBS2026.normalizedWeight
#check BBS2026.normalizedWeight_nonneg
#check BBS2026.normalizedWeight_integrable
#check BBS2026.normalizedWeight_integral
#check BBS2026.proportionalAllocation
#check BBS2026.taskTokens_proportional_coord
#check BBS2026.proportionalAllocation_integrable
#check BBS2026.proportionalAllocation_totalInference
#check BBS2026.proportionalAllocation_budgetFeasible

-- Axiomatic dependency audit

#print axioms BBS2026.normalizedWeight_nonneg
#print axioms BBS2026.normalizedWeight_integrable
#print axioms BBS2026.normalizedWeight_integral
#print axioms BBS2026.taskTokens_proportional_coord
#print axioms BBS2026.proportionalAllocation_integrable
#print axioms BBS2026.proportionalAllocation_totalInference
#print axioms BBS2026.proportionalAllocation_budgetFeasible
