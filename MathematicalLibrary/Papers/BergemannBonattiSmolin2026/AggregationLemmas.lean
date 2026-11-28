
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Definitions
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Module 05: Aggregation Lemmas

Bergemann, Bonatti and Smolin (2026).
Menu Pricing of Large Language Models.
arXiv:2502.07736v2.

Sources:
- Section 3, Equation (7), p. 8.
- Section 3, Proposition 2, p. 10.
- Appendix A, pp. 32–33.

This module develops the measure-theoretic
foundations of the dimensionality reduction.
-/

open MeasureTheory

namespace BBS2026

noncomputable section

/-! ## Aggregation Exponent -/

/-- BBS2026-AUX10:
    The aggregation exponent is positive.
-/
theorem aggregationExponent_pos
    (σ : ℝ)
    (hσ : ValidSigma σ) :
    0 < aggregationExponent σ := by
  unfold aggregationExponent
  exact div_pos zero_lt_one (sub_pos.mpr hσ.2)

/-! ## Buyer Valuation Bounds -/

/-- BBS2026-AUX11a:
    Task valuations are nonnegative.
-/
theorem taskValue_nonneg
    (w : BuyerType)
    (i : ℝ) :
    0 ≤ taskValue w i := by
  by_cases hi : 0 ≤ i ∧ i ≤ 1
  · simpa [taskValue, hi] using
      (w ⟨i, hi⟩).property.1
  · simp [taskValue, hi]

/-- BBS2026-AUX11b:
    Task valuations are bounded above by one.
-/
theorem taskValue_le_one
    (w : BuyerType)
    (i : ℝ) :
    taskValue w i ≤ 1 := by
  by_cases hi : 0 ≤ i ∧ i ≤ 1
  · simpa [taskValue, hi] using
      (w ⟨i, hi⟩).property.2
  · simp [taskValue, hi]

/-! ## Transformed Buyer Valuations -/

/-- Pointwise nonnegativity of transformed
    buyer valuations.
-/
theorem transformedType_nonneg
    (w : BuyerType)
    (σ : ℝ)
    (i : ℝ) :
    0 ≤ Real.rpow (taskValue w i)
      (aggregationExponent σ) :=
  Real.rpow_nonneg (taskValue_nonneg w i) _

/-- Transformed valuations are bounded by one
    whenever the aggregation exponent is positive.
-/
theorem transformedType_le_one
    (w : BuyerType)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (i : ℝ) :
    Real.rpow (taskValue w i)
      (aggregationExponent σ) ≤ 1 := by
  have hp := aggregationExponent_pos σ hσ
  have h :=
    Real.rpow_le_rpow
      (taskValue_nonneg w i)
      (taskValue_le_one w i)
      hp.le
  simpa only [Real.rpow_eq_pow, Real.one_rpow] using h

/-! ## Integrability -/

/-- BBS2026-AUX12:
    Transformed buyer valuations are integrable
    on the unit task interval.

    Dependencies:
    - A01: Valid returns to scale
    - P08: Bounded buyer valuations
    - FORMAL02: Almost-everywhere measurability
-/
theorem transformedType_integrable
    (w : BuyerType)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hw : MeasurableBuyer w) :
    Integrable
      (fun i : ℝ =>
        Real.rpow (taskValue w i)
          (aggregationExponent σ))
      taskMeasure := by
  letI : IsFiniteMeasure taskMeasure :=
    ⟨by simp [taskMeasure,
      Measure.restrict_apply, Real.volume_Icc]⟩
  have hp := aggregationExponent_pos σ hσ
  have hpower :
      Measurable
        (fun t : ℝ => t ^ aggregationExponent σ) :=
    (Real.continuous_rpow_const hp.le).measurable
  have hw' :
      AEMeasurable (taskValue w) taskMeasure :=
    hw
  have hcomp :
      AEMeasurable
        (fun i : ℝ =>
          taskValue w i ^ aggregationExponent σ)
        taskMeasure :=
    Measurable.comp_aemeasurable hpower hw'
  have hmeas :
      AEMeasurable
        (fun i : ℝ =>
          Real.rpow (taskValue w i)
            (aggregationExponent σ))
        taskMeasure := by
    simpa only [Real.rpow_eq_pow] using hcomp
  have hconst :
      Integrable (fun _ : ℝ => (1 : ℝ))
        taskMeasure :=
    integrable_const 1
  refine hconst.mono' hmeas.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro i
  rw [Real.norm_eq_abs,
    abs_of_nonneg (transformedType_nonneg w σ i)]
  exact transformedType_le_one w σ hσ i

/-! ## Aggregate Type Moment -/

/-- BBS2026-AUX13:
    The aggregate type moment is nonnegative.
-/
theorem typeMoment_nonneg
    (w : BuyerType)
    (σ : ℝ) :
    0 ≤ typeMoment w σ := by
  unfold typeMoment
  exact integral_nonneg
    (fun i => transformedType_nonneg w σ i)

/-- BBS2026-AUX14:
    A zero aggregate type moment implies
    that buyer valuations vanish almost everywhere.
-/
theorem taskValue_ae_zero_of_typeMoment_zero
    (w : BuyerType)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hw : MeasurableBuyer w)
    (hM : typeMoment w σ = 0) :
    taskValue w =ᵐ[taskMeasure] 0 := by
  have hfi := transformedType_integrable
    w σ hσ hw
  have hnonneg :
      0 ≤ (fun i : ℝ =>
        Real.rpow (taskValue w i)
          (aggregationExponent σ)) :=
    fun i => transformedType_nonneg w σ i
  have hzero :=
    (integral_eq_zero_iff_of_nonneg
      hnonneg hfi).mp hM
  refine hzero.mono ?_
  intro i hi
  change Real.rpow (taskValue w i)
    (aggregationExponent σ) = 0 at hi
  change taskValue w i = 0
  by_contra hn
  have hpos : 0 < taskValue w i :=
    lt_of_le_of_ne
      (taskValue_nonneg w i) (Ne.symm hn)
  exact (ne_of_gt
    (Real.rpow_pos_of_pos hpos
      (aggregationExponent σ))) hi

end

end BBS2026

-- Declaration verification

#check BBS2026.aggregationExponent_pos
#check BBS2026.taskValue_nonneg
#check BBS2026.taskValue_le_one
#check BBS2026.transformedType_nonneg
#check BBS2026.transformedType_le_one
#check BBS2026.transformedType_integrable
#check BBS2026.typeMoment_nonneg
#check BBS2026.taskValue_ae_zero_of_typeMoment_zero

-- Axiomatic dependency audit

#print axioms BBS2026.aggregationExponent_pos
#print axioms BBS2026.taskValue_nonneg
#print axioms BBS2026.taskValue_le_one
#print axioms BBS2026.transformedType_nonneg
#print axioms BBS2026.transformedType_le_one
#print axioms BBS2026.transformedType_integrable
#print axioms BBS2026.typeMoment_nonneg
#print axioms BBS2026.taskValue_ae_zero_of_typeMoment_zero
