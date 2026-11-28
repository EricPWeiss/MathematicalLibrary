import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.AllocationLemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Module 07: Payoff Lemmas

Bergemann, Bonatti and Smolin (2026).
Menu Pricing of Large Language Models.
arXiv:2502.07736v2.

Sources:
- Proposition 2, p. 10.
- Appendix A, pp. 32–33.

This module evaluates the payoff attained by
 the proportional inference allocation.

Attainment is established independently of
 the global optimality upper bound.
-/

open MeasureTheory

namespace BBS2026

noncomputable section

/-! ## Exponent Identities -/

/-- BBS2026-AUX21:
    The aggregation exponent satisfies
    1 + p * σ = p.
-/
theorem aggregationExponent_identity
    (σ : ℝ)
    (hσ : ValidSigma σ) :
    1 + aggregationExponent σ * σ =
      aggregationExponent σ := by
  unfold aggregationExponent
  field_simp [ne_of_gt (sub_pos.mpr hσ.2)] <;> ring

/-! ## Homogeneity at Zero -/

/-- BBS2026-AUX22:
    Gain homogeneity extends to all nonnegative
    scaling factors when σ is positive.

    Dependencies:
    - AUX02: Gain homogeneity
    - AUX04: Zero inference productivity
    - AUX05: Zero inference gain
-/
theorem gain_homogeneous_nonnegative
    {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (σ : ℝ)
    (hσ : 0 < σ)
    (hhom : HomogeneousInference Ψ σ)
    (r : ℝ)
    (hr : 0 ≤ r)
    (x : TokenVector J)
    (z : TokenVector K) :
    gain Ψ Φ (scaleTokens r hr x) z =
      Real.rpow r σ * gain Ψ Φ x z := by
  by_cases hr0 : r = 0
  · subst r
    have hscale :
        scaleTokens 0 hr x = zeroTokens J := by
      apply Subtype.ext
      funext j
      simp only [scaleTokens, zeroTokens, zero_mul]
    have hΨ0 :=
      inference_zero_of_homogeneity Ψ σ hσ hhom
    simp only [hscale,
      gain_zero_inference Ψ Φ hΨ0,
      Real.rpow_eq_pow,
      Real.zero_rpow (ne_of_gt hσ), zero_mul]
  · have hrpos : 0 < r :=
      lt_of_le_of_ne hr (Ne.symm hr0)
    exact gain_homogeneous_inference
      Ψ Φ σ hhom r hrpos x z

/-! ## Weighted Power Identity -/

/-- BBS2026-AUX23:
    Algebraic identity underlying aggregation.

    For p = 1 / (1 - σ),

    a * (a^p / m)^σ = a^p / m^σ.

    Valid for a ≥ 0 and m > 0.
-/
theorem weightedPower_identity
    (a m σ : ℝ)
    (ha : 0 ≤ a)
    (hm : 0 < m)
    (hσ : ValidSigma σ) :
    a * (a ^ aggregationExponent σ / m) ^ σ =
      a ^ aggregationExponent σ / m ^ σ := by
  have hp := aggregationExponent_pos σ hσ
  have hpow :
      a * a ^ (aggregationExponent σ * σ) =
        a ^ aggregationExponent σ := by
    calc
      a * a ^ (aggregationExponent σ * σ) =
          a ^ (1 + aggregationExponent σ * σ) := by
        rw [Real.rpow_add_of_nonneg ha
          zero_le_one (mul_nonneg hp.le hσ.1.le),
          Real.rpow_one]
      _ = a ^ aggregationExponent σ := by
        rw [aggregationExponent_identity σ hσ]
  rw [Real.div_rpow
    (Real.rpow_nonneg ha _) hm.le,
    ← Real.rpow_mul ha,
    ← mul_div_assoc,
    hpow]

/-! ## Candidate Allocation Payoff -/

/-- BBS2026-AUX24:
    Pointwise payoff of the proportional allocation.

    The payoff is proportional to transformed
    buyer valuations w(i)^p.
-/
theorem proportionalAllocation_taskPayoff
    {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (w : BuyerType)
    (hM : 0 < typeMoment w σ)
    (X : TokenVector J)
    (Z : TokenVector K)
    (i : ℝ) :
    taskPayoff Ψ Φ w
      (proportionalAllocation w σ X) Z i =
      Real.rpow (taskValue w i)
        (aggregationExponent σ) *
        (gain Ψ Φ X Z /
          Real.rpow (typeMoment w σ) σ) := by
  have htokens :
      taskTokens
        (proportionalAllocation w σ X) i =
        scaleTokens
          (normalizedWeight w σ i)
          (normalizedWeight_nonneg w σ i)
          X := by
    apply Subtype.ext
    funext j
    exact taskTokens_proportional_coord
      w σ hσ X i j
  unfold taskPayoff
  rw [htokens,
    gain_homogeneous_nonnegative
      Ψ Φ σ hσ.1 hhom
      (normalizedWeight w σ i)
      (normalizedWeight_nonneg w σ i)
      X Z]
  change
    taskValue w i *
      ((taskValue w i ^ aggregationExponent σ /
        typeMoment w σ) ^ σ *
        gain Ψ Φ X Z) =
      taskValue w i ^ aggregationExponent σ *
        (gain Ψ Φ X Z / typeMoment w σ ^ σ)
  rw [← mul_assoc,
    weightedPower_identity
      (taskValue w i) (typeMoment w σ) σ
      (taskValue_nonneg w i) hM hσ]
  ring

/-! ## Payoff Integrability -/

/-- BBS2026-AUX25:
    The proportional allocation generates
    an integrable weighted payoff.

    Dependencies:
    - AUX12: Transformed type integrability
    - AUX24: Pointwise payoff identity
-/
theorem proportionalAllocation_payoffIntegrable
    {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (w : BuyerType)
    (hw : MeasurableBuyer w)
    (hM : 0 < typeMoment w σ)
    (X : TokenVector J)
    (Z : TokenVector K) :
    IntegrablePayoff Ψ Φ w
      (proportionalAllocation w σ X) Z := by
  have heq :
      taskPayoff Ψ Φ w
        (proportionalAllocation w σ X) Z =
      (fun i : ℝ =>
        Real.rpow (taskValue w i)
          (aggregationExponent σ) *
          (gain Ψ Φ X Z /
            Real.rpow (typeMoment w σ) σ)) := by
    funext i
    exact proportionalAllocation_taskPayoff
      Ψ Φ σ hσ hhom w hM X Z i
  change Integrable
    (taskPayoff Ψ Φ w
      (proportionalAllocation w σ X) Z)
    taskMeasure
  rw [heq]
  exact
    (transformedType_integrable w σ hσ hw).mul_const
      (gain Ψ Φ X Z /
        Real.rpow (typeMoment w σ) σ)

/-! ## Aggregate Payoff Identity -/

/-- BBS2026-AUX26:
    The proportional allocation attains the
    aggregate payoff stated in Proposition 2.

    This is an attainment identity, not yet
    a proof of global optimality.
-/
theorem proportionalAllocation_aggregatePayoff
    {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (w : BuyerType)
    (hM : 0 < typeMoment w σ)
    (X : TokenVector J)
    (Z : TokenVector K) :
    aggregatePayoff Ψ Φ w
      (proportionalAllocation w σ X) Z =
      aggregateType w σ * gain Ψ Φ X Z := by
  unfold aggregatePayoff
  simp_rw [proportionalAllocation_taskPayoff
    Ψ Φ σ hσ hhom w hM X Z]
  rw [integral_mul_const]
  change
    typeMoment w σ *
      (gain Ψ Φ X Z / typeMoment w σ ^ σ) =
    typeMoment w σ ^ (1 - σ) * gain Ψ Φ X Z
  calc
    typeMoment w σ *
        (gain Ψ Φ X Z / typeMoment w σ ^ σ) =
      (typeMoment w σ / typeMoment w σ ^ σ) *
        gain Ψ Φ X Z := by ring
    _ = typeMoment w σ ^ (1 - σ) *
        gain Ψ Φ X Z := by
      rw [← Real.rpow_one_sub' hM.le
        (ne_of_gt (sub_pos.mpr hσ.2))]

/-! ## Admissibility -/

/-- BBS2026-AUX27:
    The proportional allocation is both budget
    feasible and payoff integrable.
-/
theorem proportionalAllocation_admissible
    {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (w : BuyerType)
    (hw : MeasurableBuyer w)
    (hM : 0 < typeMoment w σ)
    (X : TokenVector J)
    (Z : TokenVector K) :
    AdmissibleAllocation Ψ Φ w
      (proportionalAllocation w σ X) X Z := by
  constructor
  · exact proportionalAllocation_budgetFeasible
      w σ hσ hw hM X
  · exact proportionalAllocation_payoffIntegrable
      Ψ Φ σ hσ hhom w hw hM X Z

end

end BBS2026

-- Declaration verification

#check BBS2026.aggregationExponent_identity
#check BBS2026.gain_homogeneous_nonnegative
#check BBS2026.weightedPower_identity
#check BBS2026.proportionalAllocation_taskPayoff
#check BBS2026.proportionalAllocation_payoffIntegrable
#check BBS2026.proportionalAllocation_aggregatePayoff
#check BBS2026.proportionalAllocation_admissible

-- Axiomatic dependency audit

#print axioms BBS2026.aggregationExponent_identity
#print axioms BBS2026.gain_homogeneous_nonnegative
#print axioms BBS2026.weightedPower_identity
#print axioms BBS2026.proportionalAllocation_taskPayoff
#print axioms BBS2026.proportionalAllocation_payoffIntegrable
#print axioms BBS2026.proportionalAllocation_aggregatePayoff
#print axioms BBS2026.proportionalAllocation_admissible
