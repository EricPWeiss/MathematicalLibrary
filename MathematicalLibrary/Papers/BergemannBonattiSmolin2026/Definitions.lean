
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Assumptions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Module 04: Economic Definitions

Bergemann, Bonatti and Smolin (2026).
Menu Pricing of Large Language Models.
arXiv:2502.07736v2.

Sources:
- Section 2.1, Equation (3), p. 4.
- Section 3, Equation (7), p. 8.
- Section 3, Equation (8), p. 9.

This module defines the measure-theoretic task
environment and the buyer's optimization problem.

No economic theorems are asserted here.
-/

open MeasureTheory

namespace BBS2026

noncomputable section

/-! ## Measure-Theoretic Foundations -/

/-- BBS2026-FORMAL01:
    Lebesgue measure restricted to the unit interval.
-/
def taskMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Extend buyer valuations to the ambient real line.

    Outside the task interval, valuation is zero.
-/
def taskValue
    (w : BuyerType)
    (i : ℝ) : ℝ :=
  if h : 0 ≤ i ∧ i ≤ 1 then
    (w ⟨i, h⟩).val
  else
    0

/-- Extend inference allocations to the real line.

    Outside the task interval, allocation is zero.
-/
def taskTokens {J : ℕ}
    (x : InferenceAllocation J)
    (i : ℝ) : TokenVector J :=
  if h : 0 ≤ i ∧ i ≤ 1 then
    x ⟨i, h⟩
  else
    zeroTokens J

/-- BBS2026-FORMAL02:
    Almost-everywhere measurable buyer valuations.
-/
def MeasurableBuyer
    (w : BuyerType) : Prop :=
  AEMeasurable (taskValue w) taskMeasure

/-- BBS2026-FORMAL03:
    Each inference token coordinate is integrable.
-/
def IntegrableAllocation {J : ℕ}
    (x : InferenceAllocation J) : Prop :=
  ∀ j : Fin J,
    Integrable
      (fun i : ℝ => (taskTokens x i).val j)
      taskMeasure

/-! ## Aggregate Payoff -/

/-- Task-specific weighted gain. -/
def taskPayoff {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (w : BuyerType)
    (x : InferenceAllocation J)
    (z : TokenVector K)
    (i : ℝ) : ℝ :=
  taskValue w i *
    gain Ψ Φ (taskTokens x i) z

/-- BBS2026-FORMAL04:
    Integrability of the weighted gain function.
-/
def IntegrablePayoff {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (w : BuyerType)
    (x : InferenceAllocation J)
    (z : TokenVector K) : Prop :=
  Integrable
    (taskPayoff Ψ Φ w x z)
    taskMeasure

/-- BBS2026-EQ03:
    Total buyer payoff across all tasks.

    Source: Section 2.1, Equation (3), p. 4.
-/
def aggregatePayoff {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (w : BuyerType)
    (x : InferenceAllocation J)
    (z : TokenVector K) : ℝ :=
  ∫ i, taskPayoff Ψ Φ w x z i ∂taskMeasure

/-! ## Aggregate Buyer Type -/

/-- Exponent associated with returns to scale. -/
def aggregationExponent (σ : ℝ) : ℝ :=
  1 / (1 - σ)

/-- Integral of transformed buyer valuations. -/
def typeMoment
    (w : BuyerType)
    (σ : ℝ) : ℝ :=
  ∫ i, Real.rpow (taskValue w i)
    (aggregationExponent σ) ∂taskMeasure

/-- BBS2026-EQ07:
    Aggregate buyer type.

    Source: Section 3, Equation (7), p. 8.
-/
def aggregateType
    (w : BuyerType)
    (σ : ℝ) : ℝ :=
  Real.rpow (typeMoment w σ) (1 - σ)

/-! ## Aggregate Token Consumption -/

/-- Total inference tokens consumed in class j. -/
def totalInference {J : ℕ}
    (x : InferenceAllocation J)
    (j : Fin J) : ℝ :=
  ∫ i, (taskTokens x i).val j ∂taskMeasure

/-- BBS2026-EQ08-Constraint:
    Feasibility under an exact inference budget.

    Source: Section 3, Equation (8), p. 9.
-/
def BudgetFeasible {J : ℕ}
    (x : InferenceAllocation J)
    (X : TokenVector J) : Prop :=
  IntegrableAllocation x ∧
    ∀ j : Fin J,
      totalInference x j = X.val j

/-- An admissible allocation is budget feasible
    and generates an integrable payoff.
-/
def AdmissibleAllocation {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (w : BuyerType)
    (x : InferenceAllocation J)
    (X : TokenVector J)
    (Z : TokenVector K) : Prop :=
  BudgetFeasible x X ∧
    IntegrablePayoff Ψ Φ w x Z

/-! ## Buyer Optimization -/

/-- BBS2026-EQ08:
    An allocation solves the buyer's fixed-budget
    optimization problem if it is admissible and
    weakly dominates every admissible allocation.

    Source: Section 3, Equation (8), p. 9.

    This definition does not assert existence
    or uniqueness of an optimal allocation.
-/
def IsBudgetOptimal {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (w : BuyerType)
    (x : InferenceAllocation J)
    (X : TokenVector J)
    (Z : TokenVector K) : Prop :=
  AdmissibleAllocation Ψ Φ w x X Z ∧
    ∀ y : InferenceAllocation J,
      AdmissibleAllocation Ψ Φ w y X Z →
        aggregatePayoff Ψ Φ w y Z ≤
          aggregatePayoff Ψ Φ w x Z

end

end BBS2026

-- Verification of economic definitions

#check BBS2026.taskMeasure
#check BBS2026.taskValue
#check BBS2026.taskTokens
#check BBS2026.MeasurableBuyer
#check BBS2026.IntegrableAllocation
#check BBS2026.IntegrablePayoff
#check BBS2026.aggregatePayoff
#check BBS2026.aggregationExponent
#check BBS2026.typeMoment
#check BBS2026.aggregateType
#check BBS2026.totalInference
#check BBS2026.BudgetFeasible
#check BBS2026.AdmissibleAllocation
#check BBS2026.IsBudgetOptimal
