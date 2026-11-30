import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.OptimalityLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.BoundaryLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.FaceOptimalityLemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Proposition 2: Buyer Indirect Utility

Bergemann, Bonatti and Smolin (2026), Menu Pricing of Large Language Models.
Track PROP02 (replication): Proposition 2 and Appendix A.

The interior branch retains the gradient-based proof. Boundary branches
use the separately established supporting-price and zero-payoff results.
No face differentiability or globally joint strict concavity is assumed.

The utility is defined as the supremum of *admissible* aggregate payoffs;
we prove that this supremum is attained before stating the formula.
-/

open MeasureTheory

namespace BBS2026

noncomputable section

/-- The set of aggregate payoffs attainable under the specified budgets. -/
def attainablePayoffs {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (w : BuyerType) (X : TokenVector J) (Z : TokenVector K) : Set ℝ :=
  {v | ∃ x : InferenceAllocation J,
    AdmissibleAllocation Ψ Φ w x X Z ∧
      aggregatePayoff Ψ Φ w x Z = v}

/-- Gross indirect utility, before transfers. The theorem below establishes
    that the supremum is an attained maximum under the stated hypotheses. -/
def buyerIndirectUtility {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (w : BuyerType) (X : TokenVector J) (Z : TokenVector K) : ℝ :=
  sSup (attainablePayoffs Ψ Φ w X Z)

/-- PROP02: Existence of an optimal allocation attaining the aggregation
    formula. The assumptions are the explicit dependencies of this proof. -/
theorem proposition2_attainment {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (hmono : MonotoneTechnology Ψ) (hstrict : StrictlyConcaveTechnology Ψ)
    (hd : DifferentiableInference Ψ)
    (w : BuyerType) (hw : MeasurableBuyer w)
    (X : TokenVector J) (Z : TokenVector K) (hΦ : 0 ≤ Φ Z) :
    ∃ x : InferenceAllocation J,
      IsBudgetOptimal Ψ Φ w x X Z ∧
        aggregatePayoff Ψ Φ w x Z = aggregateType w σ * gain Ψ Φ X Z := by
  classical
  -- Degenerate type moment: the constant allocation attains zero payoff.
  by_cases hM0 : typeMoment w σ = 0
  · exact ⟨constantAllocation X,
      budgetOptimal_typeMoment_zero Ψ Φ σ hσ w hw hM0 X Z⟩
  -- Degenerate fine-tuning productivity.
  by_cases hΦ0 : Φ Z = 0
  · exact ⟨constantAllocation X,
      budgetOptimal_fineTuning_zero Ψ Φ σ w X Z hΦ0⟩
  -- Degenerate aggregate inference budget.
  by_cases hX0 : X = zeroTokens J
  · subst X
    exact ⟨constantAllocation (zeroTokens J),
      budgetOptimal_budget_zero Ψ Φ σ hσ hhom w Z⟩
  have hM : 0 < typeMoment w σ :=
    lt_of_le_of_ne (typeMoment_nonneg w σ) (Ne.symm hM0)
  refine ⟨proportionalAllocation w σ X, ?_, ?_⟩
  · -- Preserve the original gradient proof for interior budgets.
    by_cases hX : ∀ j : Fin J, 0 < X.val j
    · exact proportionalAllocation_budgetOptimal_interior
        Ψ Φ σ hσ hhom hmono hstrict hd w hw hM X hX Z hΦ
    · -- The supplementary certificate handles non-differentiable faces.
      exact proportionalAllocation_budgetOptimal_face
        Ψ Φ σ hσ hhom hmono hstrict w hw hM X Z hΦ
  · exact proportionalAllocation_aggregatePayoff Ψ Φ σ hσ hhom w hM X Z

/-- PROP02: The aggregation formula is the greatest attainable payoff. -/
theorem proposition2_isGreatest {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (hmono : MonotoneTechnology Ψ) (hstrict : StrictlyConcaveTechnology Ψ)
    (hd : DifferentiableInference Ψ)
    (w : BuyerType) (hw : MeasurableBuyer w)
    (X : TokenVector J) (Z : TokenVector K) (hΦ : 0 ≤ Φ Z) :
    IsGreatest (attainablePayoffs Ψ Φ w X Z)
      (aggregateType w σ * gain Ψ Φ X Z) := by
  obtain ⟨x, hx, hv⟩ :=
    proposition2_attainment Ψ Φ σ hσ hhom hmono hstrict hd w hw X Z hΦ
  constructor
  · exact ⟨x, hx.1, hv⟩
  · intro v hv_mem
    change ∃ y : InferenceAllocation J,
      AdmissibleAllocation Ψ Φ w y X Z ∧
        aggregatePayoff Ψ Φ w y Z = v at hv_mem
    obtain ⟨y, hy, hyv⟩ := hv_mem
    calc
      v = aggregatePayoff Ψ Φ w y Z := hyv.symm
      _ ≤ aggregatePayoff Ψ Φ w x Z := hx.2 y hy
      _ = aggregateType w σ * gain Ψ Φ X Z := hv

/-- BBS2026-PROP02: Buyer Indirect Utility, Proposition 2.
    U(w, X, Z) = θ(w) Ψ(X) Φ(Z). -/
theorem proposition2 {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (hmono : MonotoneTechnology Ψ) (hstrict : StrictlyConcaveTechnology Ψ)
    (hd : DifferentiableInference Ψ)
    (w : BuyerType) (hw : MeasurableBuyer w)
    (X : TokenVector J) (Z : TokenVector K) (hΦ : 0 ≤ Φ Z) :
    buyerIndirectUtility Ψ Φ w X Z = aggregateType w σ * gain Ψ Φ X Z := by
  unfold buyerIndirectUtility
  exact (proposition2_isGreatest Ψ Φ σ hσ hhom hmono hstrict hd w hw X Z hΦ).csSup_eq

/-- Expanded economic notation for the same theorem. -/
theorem proposition2_expanded {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (hmono : MonotoneTechnology Ψ) (hstrict : StrictlyConcaveTechnology Ψ)
    (hd : DifferentiableInference Ψ)
    (w : BuyerType) (hw : MeasurableBuyer w)
    (X : TokenVector J) (Z : TokenVector K) (hΦ : 0 ≤ Φ Z) :
    buyerIndirectUtility Ψ Φ w X Z =
      Real.rpow (∫ i, Real.rpow (taskValue w i) (1 / (1 - σ)) ∂taskMeasure)
        (1 - σ) * (Ψ X * Φ Z) := by
  simpa only [aggregateType, typeMoment, aggregationExponent, gain] using
    proposition2 Ψ Φ σ hσ hhom hmono hstrict hd w hw X Z hΦ

end
end BBS2026

#check BBS2026.proposition2
#check BBS2026.proposition2_expanded
#print axioms BBS2026.proposition2_attainment
#print axioms BBS2026.proposition2_isGreatest
#print axioms BBS2026.proposition2
#print axioms BBS2026.proposition2_expanded
