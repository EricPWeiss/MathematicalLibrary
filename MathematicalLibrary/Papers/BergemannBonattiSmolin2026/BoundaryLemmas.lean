import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.OptimalityLemmas

/-!
# Module 12: Boundary Lemmas

Bergemann, Bonatti and Smolin (2026), Menu Pricing of Large Language Models.
Source: Appendix A, proof of Proposition 2, pp. 32–33.
Track: PROP02 (replication, with explicit boundary arguments).

This module establishes degenerate payoff cases and the restriction of
feasible allocations to the active face of the aggregate budget.
It does not assume that interior differentiability extends to that face.
-/

open MeasureTheory

namespace BBS2026

noncomputable section

/-- BBS2026-AUX50: The unit task interval has unit measure. -/
theorem taskMeasure_mass_one : taskMeasure Set.univ = 1 := by
  simp [taskMeasure, Real.volume_Icc]

/-- The constant allocation is a feasible fallback when the type moment vanishes. -/
def constantAllocation {J : ℕ} (X : TokenVector J) : InferenceAllocation J :=
  fun _ => X

/-- The extension of a constant allocation is constant on the task interval. -/
theorem taskTokens_constant_ae {J : ℕ} (X : TokenVector J) :
    taskTokens (constantAllocation X) =ᵐ[taskMeasure] (fun _ : ℝ => X) := by
  have hmem : ∀ᵐ i ∂taskMeasure, i ∈ Set.Icc (0 : ℝ) 1 := by
    unfold taskMeasure
    exact ae_restrict_mem measurableSet_Icc
  filter_upwards [hmem] with i hi
  have hi' : 0 ≤ i ∧ i ≤ 1 := hi
  simp [taskTokens, constantAllocation, hi']

/-- BBS2026-AUX51: A constant allocation exhausts the budget on a unit interval. -/
theorem constantAllocation_budgetFeasible {J : ℕ} (X : TokenVector J) :
    BudgetFeasible (constantAllocation X) X := by
  letI : IsFiniteMeasure taskMeasure := ⟨by
    rw [taskMeasure_mass_one]
    exact ENNReal.one_lt_top⟩
  have heq (j : Fin J) :
      (fun i : ℝ => (taskTokens (constantAllocation X) i).val j) =ᵐ[taskMeasure]
        (fun _ : ℝ => X.val j) := by
    filter_upwards [taskTokens_constant_ae X] with i hi
    exact congrArg (fun t : TokenVector J => t.val j) hi
  constructor
  · intro j
    exact (integrable_const (X.val j)).congr (heq j).symm
  · intro j
    unfold totalInference
    calc
      (∫ i, (taskTokens (constantAllocation X) i).val j ∂taskMeasure) =
          ∫ _ : ℝ, X.val j ∂taskMeasure := integral_congr_ae (heq j)
      _ = X.val j := by
        rw [integral_const]
        simp [Measure.real, taskMeasure_mass_one]

/-- BBS2026-AUX52: A zero aggregate coordinate forces zero task inputs a.e. -/
theorem budgetFeasible_zero_coord_ae {J : ℕ}
    (x : InferenceAllocation J) (X : TokenVector J)
    (hx : BudgetFeasible x X) (j : Fin J) (hj : X.val j = 0) :
    (fun i : ℝ => (taskTokens x i).val j) =ᵐ[taskMeasure] (0 : ℝ → ℝ) := by
  have hnonneg : (0 : ℝ → ℝ) ≤ fun i : ℝ => (taskTokens x i).val j :=
    fun i => (taskTokens x i).property j
  have hzero : (∫ i, (taskTokens x i).val j ∂taskMeasure) = 0 :=
    (hx.2 j).trans hj
  exact (integral_eq_zero_iff_of_nonneg hnonneg (hx.1 j)).mp hzero

/-- A token vector belongs to the coordinate face selected by X. -/
def OnBudgetFace {J : ℕ} (X t : TokenVector J) : Prop :=
  ∀ j : Fin J, X.val j = 0 → t.val j = 0

/-- BBS2026-AUX53: All feasible allocations lie on the active budget face a.e. -/
theorem budgetFeasible_onFace_ae {J : ℕ}
    (x : InferenceAllocation J) (X : TokenVector J)
    (hx : BudgetFeasible x X) :
    ∀ᵐ i ∂taskMeasure, OnBudgetFace X (taskTokens x i) := by
  have hcoord : ∀ j : Fin J, ∀ᵐ i ∂taskMeasure,
      X.val j = 0 → (taskTokens x i).val j = 0 := by
    intro j
    by_cases hj : X.val j = 0
    · filter_upwards [budgetFeasible_zero_coord_ae x X hx j hj] with i hi
      exact fun _ => hi
    · exact Filter.Eventually.of_forall (fun _ h => (hj h).elim)
  unfold OnBudgetFace
  exact ae_all_iff.mpr hcoord

/-- BBS2026-AUX54: A zero aggregate vector forces all task inputs to vanish a.e. -/
theorem budgetFeasible_zero_ae {J : ℕ}
    (x : InferenceAllocation J) (hx : BudgetFeasible x (zeroTokens J)) :
    taskTokens x =ᵐ[taskMeasure] (fun _ : ℝ => zeroTokens J) := by
  filter_upwards [budgetFeasible_onFace_ae x (zeroTokens J) hx] with i hi
  apply Subtype.ext
  funext j
  exact hi j rfl

/-- A payoff function vanishing a.e. is integrable and has integral zero. -/
theorem payoff_zero_of_ae {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (w : BuyerType) (x : InferenceAllocation J) (Z : TokenVector K)
    (h : taskPayoff Ψ Φ w x Z =ᵐ[taskMeasure] (0 : ℝ → ℝ)) :
    IntegrablePayoff Ψ Φ w x Z ∧ aggregatePayoff Ψ Φ w x Z = 0 := by
  constructor
  · unfold IntegrablePayoff
    exact (integrable_zero ℝ ℝ taskMeasure).congr h.symm
  · unfold aggregatePayoff
    rw [integral_congr_ae h]
    simp

/-- BBS2026-AUX55: When M = 0, every allocation yields zero payoff. -/
theorem payoff_zero_of_typeMoment_zero {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ) (w : BuyerType) (hw : MeasurableBuyer w)
    (hM : typeMoment w σ = 0) (x : InferenceAllocation J) (Z : TokenVector K) :
    IntegrablePayoff Ψ Φ w x Z ∧ aggregatePayoff Ψ Φ w x Z = 0 := by
  apply payoff_zero_of_ae
  filter_upwards [taskValue_ae_zero_of_typeMoment_zero w σ hσ hw hM] with i hi
  change taskPayoff Ψ Φ w x Z i = 0
  have hi' : taskValue w i = 0 := hi
  simp [taskPayoff, hi']

/-- BBS2026-AUX56: Zero fine-tuning productivity gives zero payoff everywhere. -/
theorem payoff_zero_of_fineTuning_zero {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (w : BuyerType) (x : InferenceAllocation J) (Z : TokenVector K)
    (hΦ : Φ Z = 0) :
    IntegrablePayoff Ψ Φ w x Z ∧ aggregatePayoff Ψ Φ w x Z = 0 := by
  apply payoff_zero_of_ae
  exact Filter.Eventually.of_forall (fun i => by simp [taskPayoff, gain, hΦ])

/-- BBS2026-AUX57: A zero inference budget gives zero payoff for feasible allocations. -/
theorem payoff_zero_of_budget_zero {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ) (hhom : HomogeneousInference Ψ σ)
    (w : BuyerType) (x : InferenceAllocation J) (Z : TokenVector K)
    (hx : BudgetFeasible x (zeroTokens J)) :
    IntegrablePayoff Ψ Φ w x Z ∧ aggregatePayoff Ψ Φ w x Z = 0 := by
  apply payoff_zero_of_ae
  have hΨ0 := inference_zero_of_homogeneity Ψ σ hσ.1 hhom
  filter_upwards [budgetFeasible_zero_ae x hx] with i hi
  change taskPayoff Ψ Φ w x Z i = 0
  have hi' : taskTokens x i = zeroTokens J := hi
  simp [taskPayoff, gain, hi', hΨ0]

/-- BBS2026-AUX58: Attainment and the aggregation identity when M = 0. -/
theorem budgetOptimal_typeMoment_zero {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ) (w : BuyerType) (hw : MeasurableBuyer w)
    (hM : typeMoment w σ = 0) (X : TokenVector J) (Z : TokenVector K) :
    IsBudgetOptimal Ψ Φ w (constantAllocation X) X Z ∧
      aggregatePayoff Ψ Φ w (constantAllocation X) Z =
        aggregateType w σ * gain Ψ Φ X Z := by
  have hx := payoff_zero_of_typeMoment_zero Ψ Φ σ hσ w hw hM (constantAllocation X) Z
  constructor
  · refine ⟨⟨constantAllocation_budgetFeasible X, hx.1⟩, ?_⟩
    intro y _
    rw [(payoff_zero_of_typeMoment_zero Ψ Φ σ hσ w hw hM y Z).2, hx.2]
  · rw [hx.2]
    unfold aggregateType
    rw [hM]
    change 0 = (0 : ℝ) ^ (1 - σ) * gain Ψ Φ X Z
    rw [Real.zero_rpow (ne_of_gt (sub_pos.mpr hσ.2)), zero_mul]

/-- BBS2026-AUX59: Attainment and the aggregation identity when fine-tuning gain is zero. -/
theorem budgetOptimal_fineTuning_zero {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (w : BuyerType) (X : TokenVector J) (Z : TokenVector K)
    (hΦ : Φ Z = 0) :
    IsBudgetOptimal Ψ Φ w (constantAllocation X) X Z ∧
      aggregatePayoff Ψ Φ w (constantAllocation X) Z =
        aggregateType w σ * gain Ψ Φ X Z := by
  have hx := payoff_zero_of_fineTuning_zero Ψ Φ w (constantAllocation X) Z hΦ
  constructor
  · refine ⟨⟨constantAllocation_budgetFeasible X, hx.1⟩, ?_⟩
    intro y _
    rw [(payoff_zero_of_fineTuning_zero Ψ Φ w y Z hΦ).2, hx.2]
  · simp [hx.2, gain, hΦ]

/-- BBS2026-AUX60: Attainment and the aggregation identity at the zero budget. -/
theorem budgetOptimal_budget_zero {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ) (hhom : HomogeneousInference Ψ σ)
    (w : BuyerType) (Z : TokenVector K) :
    IsBudgetOptimal Ψ Φ w (constantAllocation (zeroTokens J)) (zeroTokens J) Z ∧
      aggregatePayoff Ψ Φ w (constantAllocation (zeroTokens J)) Z =
        aggregateType w σ * gain Ψ Φ (zeroTokens J) Z := by
  have hf := constantAllocation_budgetFeasible (zeroTokens J)
  have hx := payoff_zero_of_budget_zero Ψ Φ σ hσ hhom w _ Z hf
  constructor
  · refine ⟨⟨hf, hx.1⟩, ?_⟩
    intro y hy
    rw [(payoff_zero_of_budget_zero Ψ Φ σ hσ hhom w y Z hy.1).2, hx.2]
  · rw [hx.2, gain_zero_inference Ψ Φ
      (inference_zero_of_homogeneity Ψ σ hσ.1 hhom) Z, mul_zero]

end
end BBS2026

#print axioms BBS2026.taskMeasure_mass_one
#print axioms BBS2026.taskTokens_constant_ae
#print axioms BBS2026.constantAllocation_budgetFeasible
#print axioms BBS2026.budgetFeasible_zero_coord_ae
#print axioms BBS2026.budgetFeasible_onFace_ae
#print axioms BBS2026.budgetFeasible_zero_ae
#print axioms BBS2026.payoff_zero_of_ae
#print axioms BBS2026.payoff_zero_of_typeMoment_zero
#print axioms BBS2026.payoff_zero_of_fineTuning_zero
#print axioms BBS2026.payoff_zero_of_budget_zero
#print axioms BBS2026.budgetOptimal_typeMoment_zero
#print axioms BBS2026.budgetOptimal_fineTuning_zero
#print axioms BBS2026.budgetOptimal_budget_zero
