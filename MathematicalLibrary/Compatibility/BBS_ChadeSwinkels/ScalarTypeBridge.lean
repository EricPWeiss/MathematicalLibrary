import MathematicalLibrary.Compatibility.BBS_ChadeSwinkels.Correspondence
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Propositions

/-!
# BRIDGE — common consumer type across exclusive providers

BBS (2026), arXiv:2502.07736v2, Eq. (7), Proposition 2 (Section 3,
pp. 8–10); CS (2021), Section 3, pp. 1270–1272.
Apply the existing Proposition 2 to each provider with the SAME
inference homogeneity exponent. Token dimensions and fine-tuning
technologies may differ. The result is a payoff/choice/IC bridge,
not a replication of unrestricted multi-homing (BBS Lemma 2).

The population measure is separate from taskMeasure. Its pushforward
is the scalar law. Measurability across the population is an explicit
hypothesis; existence of a continuous positive density is not inferred.
-/

open Set MeasureTheory BBS2026 ChadeSwinkels2021

namespace BBSChadeSwinkels
noncomputable section

theorem aggregateType_mem_typeSet (w : BuyerType) (σ : ℝ)
    (hσ : ValidSigma σ) (hw : MeasurableBuyer w) :
    aggregateType w σ ∈ typeSet := by
  have hm : typeMoment w σ ≤ 1 := by
    have hi := transformedType_integrable w σ hσ hw
    letI : IsFiniteMeasure taskMeasure :=
      ⟨by simp [Measure.real, taskMeasure_mass_one]⟩
    have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) taskMeasure :=
      integrable_const 1
    have hle := integral_mono hi hconst (transformedType_le_one w σ hσ)
    have hone : (∫ _ : ℝ, (1 : ℝ) ∂taskMeasure) = 1 := by
      simp [Measure.real, taskMeasure_mass_one]
    change typeMoment w σ ≤ ∫ _ : ℝ, (1 : ℝ) ∂taskMeasure at hle
    exact hle.trans_eq hone
  change 0 ≤ aggregateType w σ ∧ aggregateType w σ ≤ 1
  constructor
  · exact Real.rpow_nonneg (typeMoment_nonneg w σ) _
  · unfold aggregateType
    simpa only [Real.rpow_eq_pow, Real.one_rpow] using
      (Real.rpow_le_rpow (typeMoment_nonneg w σ) hm
        (sub_nonneg.mpr hσ.2.le))

/-- The same type works for every budget and price at every provider.
The quantifier is over all contracts, not only the realized contracts. -/
theorem common_scalar_netPayoff {N : ℕ} (J K : Fin N → ℕ)
    (Ψ : ∀ i, InferenceTechnology (J i))
    (Φ : ∀ i, FineTuningTechnology (K i))
    (σ : ℝ) (hσ : ValidSigma σ)
    (hhom : ∀ i, HomogeneousInference (Ψ i) σ)
    (hmono : ∀ i, MonotoneTechnology (Ψ i))
    (hstrict : ∀ i, StrictlyConcaveTechnology (Ψ i))
    (hd : ∀ i, DifferentiableInference (Ψ i))
    (hΦ : ∀ i, NonnegativeTechnology (Φ i))
    (w : BuyerType) (hw : MeasurableBuyer w)
    (κ β : Fin N → ℝ) (H h : ℝ → ℝ) :
    aggregateType w σ ∈ typeSet ∧
    ∀ (i : Fin N) (X : TokenVector (J i)) (Z : TokenVector (K i)) (t : ℝ),
      buyerIndirectUtility (Ψ i) (Φ i) w X Z - t =
        agentPayoff (bbsPrimitives κ β H h)
          (gain (Ψ i) (Φ i) X Z) (aggregateType w σ) t := by
  refine ⟨aggregateType_mem_typeSet w σ hσ hw, ?_⟩
  intro i X Z t
  rw [proposition2 (Ψ i) (Φ i) σ hσ (hhom i) (hmono i)
    (hstrict i) (hd i) w hw X Z (hΦ i Z), buyerPayoff_eq]

/-- Every pair of underlying token contracts has exactly the same
preference ordering in the reduced game, including ties. -/
theorem common_scalar_contractComparison {N : ℕ} (J K : Fin N → ℕ)
    (Ψ : ∀ i, InferenceTechnology (J i))
    (Φ : ∀ i, FineTuningTechnology (K i))
    (σ : ℝ) (hσ : ValidSigma σ)
    (hhom : ∀ i, HomogeneousInference (Ψ i) σ)
    (hmono : ∀ i, MonotoneTechnology (Ψ i))
    (hstrict : ∀ i, StrictlyConcaveTechnology (Ψ i))
    (hd : ∀ i, DifferentiableInference (Ψ i))
    (hΦ : ∀ i, NonnegativeTechnology (Φ i))
    (w : BuyerType) (hw : MeasurableBuyer w)
    (i j : Fin N) (X : TokenVector (J i)) (Z : TokenVector (K i))
    (Y : TokenVector (J j)) (W : TokenVector (K j)) (t p : ℝ) :
    (buyerIndirectUtility (Ψ i) (Φ i) w X Z - t ≤
      buyerIndirectUtility (Ψ j) (Φ j) w Y W - p) ↔
    (aggregateType w σ * gain (Ψ i) (Φ i) X Z - t ≤
      aggregateType w σ * gain (Ψ j) (Φ j) Y W - p) := by
  rw [proposition2 (Ψ i) (Φ i) σ hσ (hhom i) (hmono i)
    (hstrict i) (hd i) w hw X Z (hΦ i Z),
    proposition2 (Ψ j) (Φ j) σ hσ (hhom j) (hmono j)
    (hstrict j) (hd j) w hw Y W (hΦ j W)]

/-- A scalar distribution is the pushforward of the population law,
not the measure over tasks in the buyer's optimization problem. -/
def scalarTypeLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (w : Ω → BuyerType) (σ : ℝ) : Measure ℝ :=
  Measure.map (fun ω => aggregateType (w ω) σ) μ

theorem scalarTypeLaw_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (w : Ω → BuyerType) (σ : ℝ)
    (hm : Measurable (fun ω => aggregateType (w ω) σ))
    (A : Set ℝ) (hA : MeasurableSet A) :
    scalarTypeLaw μ w σ A =
      μ ((fun ω => aggregateType (w ω) σ) ⁻¹' A) := by
  exact Measure.map_apply hm hA

theorem scalarTypeLaw_supported {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (w : Ω → BuyerType) (σ : ℝ)
    (hσ : ValidSigma σ) (hw : ∀ ω, MeasurableBuyer (w ω))
    (hm : Measurable (fun ω => aggregateType (w ω) σ)) :
    scalarTypeLaw μ w σ typeSetᶜ = 0 := by
  have hA : MeasurableSet (typeSetᶜ : Set ℝ) := by
    unfold typeSet
    exact measurableSet_Icc.compl
  rw [scalarTypeLaw_apply μ w σ hm (typeSetᶜ) hA]
  have he : (fun ω => aggregateType (w ω) σ) ⁻¹' typeSetᶜ = ∅ := by
    ext ω
    have hmem := aggregateType_mem_typeSet (w ω) σ hσ (hw ω)
    change (¬ aggregateType (w ω) σ ∈ typeSet) ↔ False
    exact ⟨fun hn => hn hmem, False.elim⟩
  rw [he, measure_empty]

/-- A simple realization of any scalar type by a constant task profile. -/
def constantBuyer (θ : BBS2026.UnitInterval) : BuyerType := fun _ => θ

theorem constantBuyer_measurable (θ : BBS2026.UnitInterval) :
    MeasurableBuyer (constantBuyer θ) := by
  classical
  unfold MeasurableBuyer
  have he : taskValue (constantBuyer θ) =
      (Icc (0 : ℝ) 1).indicator (fun _ => θ.val) := by
    funext x
    by_cases hx : 0 ≤ x ∧ x ≤ 1
    · simp [taskValue, constantBuyer, Set.indicator, hx]
    · simp [taskValue, constantBuyer, Set.indicator, hx]
  rw [he]
  exact (measurable_const.indicator measurableSet_Icc).aemeasurable

theorem aggregateType_constantBuyer (θ : BBS2026.UnitInterval) (σ : ℝ)
    (hσ : ValidSigma σ) : aggregateType (constantBuyer θ) σ = θ.val := by
  have he : typeMoment (constantBuyer θ) σ =
      Real.rpow θ.val (aggregationExponent σ) := by
    unfold typeMoment
    calc
      _ = ∫ _ : ℝ, Real.rpow θ.val (aggregationExponent σ) ∂taskMeasure := by
        apply integral_congr_ae
        unfold taskMeasure
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
          measurableSet_Icc] with x hx
        have hx' : 0 ≤ x ∧ x ≤ 1 := hx
        simp [taskValue, constantBuyer, hx']
      _ = _ := by simp [Measure.real, taskMeasure_mass_one]
  unfold aggregateType
  rw [he]
  change (θ.val ^ aggregationExponent σ) ^ (1 - σ) = θ.val
  rw [← Real.rpow_mul θ.property.1]
  have hp : aggregationExponent σ * (1 - σ) = 1 := by
    unfold aggregationExponent
    exact div_mul_cancel₀ 1 (ne_of_gt (sub_pos.mpr hσ.2))
  rw [hp, Real.rpow_one]

/-- Any law of [0,1]-valued scalar types can be represented exactly
by the corresponding population of constant task profiles (for a measurable
scalar type map). The equality of Lean pushforwards itself also holds
without measurability, but is then not a claim about a probability law.
This is a realization result, not a density theorem for arbitrary buyers. -/
theorem scalarTypeLaw_constantBuyers {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (θ : Ω → BBS2026.UnitInterval) (σ : ℝ)
    (hσ : ValidSigma σ) :
    scalarTypeLaw μ (fun ω => constantBuyer (θ ω)) σ =
      Measure.map (fun ω => (θ ω).val) μ := by
  have he : (fun ω => aggregateType (constantBuyer (θ ω)) σ) =
      fun ω => (θ ω).val :=
    funext (fun ω => aggregateType_constantBuyer (θ ω) σ hσ)
  unfold scalarTypeLaw
  rw [he]

end
end BBSChadeSwinkels

#print axioms BBSChadeSwinkels.aggregateType_mem_typeSet
#print axioms BBSChadeSwinkels.common_scalar_netPayoff
#print axioms BBSChadeSwinkels.common_scalar_contractComparison
#print axioms BBSChadeSwinkels.scalarTypeLaw_apply
#print axioms BBSChadeSwinkels.scalarTypeLaw_supported
#print axioms BBSChadeSwinkels.constantBuyer_measurable
#print axioms BBSChadeSwinkels.aggregateType_constantBuyer

#print axioms BBSChadeSwinkels.scalarTypeLaw_constantBuyers
