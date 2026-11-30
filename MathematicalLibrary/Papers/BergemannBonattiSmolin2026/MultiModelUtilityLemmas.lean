import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.MultiModelPayoffTheorem

/-!
# BBS2026 — REP-LEM02, step 4: Link equation (18) to Proposition 2

Source: arXiv:2502.07736v2, Section 5, p. 15, equations (18)–(19).
The paper invokes Proposition 2 for the tasks assigned to a given model.
We represent that task subset by a buyer with zero valuation elsewhere
and identify its aggregate type with the restricted moment. For a
positive restricted moment the proportional optimizer spends no
inference tokens outside the assigned tasks, so the positive-mass
case respects the exclusive task assignment.

The final lemma2 theorem optimizes the reduced partition payoff (19).
The masked utility is the existing exact-budget Proposition 2
problem. When a restricted moment is zero, a masked payoff is zero
but an exact positive budget need not be spendable inside an empty
task set. Do not equate exact-budget disjoint-support feasibility
with free disposal at this boundary without a separate audit.
-/

open MeasureTheory
open scoped BigOperators

namespace BBS2026
namespace Lemma2Replication
noncomputable section

/-- REP-LEM02-D11: The valuation restricted to the assigned task set. -/
def restrictedBuyer (w : BuyerType) (I : Set ℝ) : BuyerType := by
  classical
  exact fun i => if i.val ∈ I then w i else ⟨0, le_refl 0, zero_le_one⟩

/-- REP-LEM02-L01: Masking tasks agrees with the ambient indicator. -/
theorem restrictedBuyer_taskValue (w : BuyerType) (I : Set ℝ) :
    taskValue (restrictedBuyer w I) = I.indicator (taskValue w) := by
  classical
  funext i
  by_cases hi : 0 ≤ i ∧ i ≤ 1 <;> by_cases hj : i ∈ I <;>
    simp [taskValue, restrictedBuyer, Set.indicator, hi, hj]

/-- REP-LEM02-L02: Measurability is preserved by restricting the tasks. -/
theorem restrictedBuyer_measurable (w : BuyerType) (I : Set ℝ)
    (hw : MeasurableBuyer w) (hI : MeasurableSet I) :
    MeasurableBuyer (restrictedBuyer w I) := by
  unfold MeasurableBuyer
  rw [restrictedBuyer_taskValue]
  exact (show AEMeasurable (taskValue w) taskMeasure from hw).indicator hI

/-- REP-LEM02-L03: The aggregate type moment is the integral on I. -/
theorem restrictedBuyer_typeMoment (w : BuyerType) (σ : ℝ)
    (hσ : ValidSigma σ) (I : Set ℝ) (hI : MeasurableSet I) :
    typeMoment (restrictedBuyer w I) σ = partitionMass w σ I := by
  classical
  have heq : (fun i => Real.rpow (taskValue (restrictedBuyer w I) i)
      (aggregationExponent σ)) =
        I.indicator (fun i => Real.rpow (taskValue w i) (aggregationExponent σ)) := by
    funext i
    rw [restrictedBuyer_taskValue]
    by_cases hi : i ∈ I
    · simp [Set.indicator, hi]
    · simp [Set.indicator, hi, Real.zero_rpow
        (ne_of_gt (aggregationExponent_pos σ hσ))]
  unfold typeMoment partitionMass
  rw [heq, integral_indicator hI]
  simp only [Real.rpow_eq_pow]

/-- REP-LEM02-L04: Equation (18) from Proposition 2, using a masked type. -/
theorem restrictedBuyer_utility {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (hmono : MonotoneTechnology Ψ) (hstrict : StrictlyConcaveTechnology Ψ)
    (hd : DifferentiableInference Ψ)
    (w : BuyerType) (hw : MeasurableBuyer w)
    (I : Set ℝ) (hI : MeasurableSet I)
    (X : TokenVector J) (Z : TokenVector K) (hΦ : 0 ≤ Φ Z) :
    buyerIndirectUtility Ψ Φ (restrictedBuyer w I) X Z =
      gain Ψ Φ X Z * partitionMass w σ I ^ (1 - σ) := by
  rw [proposition2 Ψ Φ σ hσ hhom hmono hstrict hd
    (restrictedBuyer w I) (restrictedBuyer_measurable w I hw hI) X Z hΦ]
  unfold aggregateType
  rw [restrictedBuyer_typeMoment w σ hσ I hI]
  change partitionMass w σ I ^ (1 - σ) * gain Ψ Φ X Z = _
  ring

/-- REP-LEM02-L05: The positive-moment proportional optimizer assigns
no inference tokens outside the model's task set. -/
theorem restrictedAllocation_support {J : ℕ} (w : BuyerType) (σ : ℝ)
    (hσ : ValidSigma σ) (I : Set ℝ) (X : TokenVector J) (i : ℝ)
    (hi : i ∉ I) :
    taskTokens (proportionalAllocation (restrictedBuyer w I) σ X) i =
      zeroTokens J := by
  apply Subtype.ext
  funext j
  rw [taskTokens_proportional_coord (restrictedBuyer w I) σ hσ X i j]
  have hz : taskValue (restrictedBuyer w I) i = 0 := by
    rw [restrictedBuyer_taskValue]
    exact Set.indicator_of_notMem hi _
  change normalizedWeight (restrictedBuyer w I) σ i * X.val j = 0
  unfold normalizedWeight
  rw [hz, Real.rpow_eq_pow,
    Real.zero_rpow (ne_of_gt (aggregationExponent_pos σ hσ)), zero_div, zero_mul]

/-- REP-LEM02-L06: Equation (19) is the sum of the model-specific
masked indirect utilities delivered by Proposition 2. -/
theorem partitionPayoff_eq_sum_indirectUtilities {L J K : ℕ}
    (Ψ : Fin L → InferenceTechnology J) (Φ : Fin L → FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ)
    (hhom : ∀ l, HomogeneousInference (Ψ l) σ)
    (hmono : ∀ l, MonotoneTechnology (Ψ l))
    (hstrict : ∀ l, StrictlyConcaveTechnology (Ψ l))
    (hd : ∀ l, DifferentiableInference (Ψ l))
    (w : BuyerType) (hw : MeasurableBuyer w)
    (I : Fin L → Set ℝ) (hI : IsTaskPartition 0 1 I)
    (X : Fin L → TokenVector J) (Z : Fin L → TokenVector K)
    (hΦ : ∀ l, 0 ≤ Φ l (Z l)) :
    partitionPayoff w σ (fun l => gain (Ψ l) (Φ l) (X l) (Z l)) I =
      ∑ l, buyerIndirectUtility (Ψ l) (Φ l) (restrictedBuyer w (I l))
        (X l) (Z l) := by
  unfold partitionPayoff massPayoff
  apply Finset.sum_congr rfl
  intro l _
  exact (restrictedBuyer_utility (Ψ l) (Φ l) σ hσ (hhom l) (hmono l)
    (hstrict l) (hd l) w hw (I l) (hI.measurable l) (X l) (Z l) (hΦ l)).symm

end
end Lemma2Replication
end BBS2026

#print axioms BBS2026.Lemma2Replication.restrictedBuyer_taskValue
#print axioms BBS2026.Lemma2Replication.restrictedBuyer_measurable
#print axioms BBS2026.Lemma2Replication.restrictedBuyer_typeMoment
#print axioms BBS2026.Lemma2Replication.restrictedBuyer_utility
#print axioms BBS2026.Lemma2Replication.restrictedAllocation_support
#print axioms BBS2026.Lemma2Replication.partitionPayoff_eq_sum_indirectUtilities
