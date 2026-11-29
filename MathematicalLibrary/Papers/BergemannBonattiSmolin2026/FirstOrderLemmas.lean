import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.GradientRayLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.AllocationLemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Module 10: First-Order Lemmas

Bergemann, Bonatti and Smolin (2026).
Menu Pricing of Large Language Models.
arXiv:2502.07736v2.

Source: Appendix A, Proof of Proposition 2, pp. 32–33.
Research track: PROP02 — Original first-order-condition proof.

This module derives the proportional allocation from first-order
conditions and budget constraints. The validity and sufficiency
of these conditions are established separately.
-/

open MeasureTheory

namespace BBS2026

noncomputable section

/-! ## Exponent Conversion -/

/-- BBS2026-AUX37: The gradient-ray exponent equals the negative
aggregation exponent. -/
theorem inverseGradientExponent (σ : ℝ) :
    (σ - 1)⁻¹ = -aggregationExponent σ := by
  unfold aggregationExponent
  rw [one_div, show σ - 1 = -(1 - σ) by ring, inv_neg]

/-- BBS2026-AUX38: Convert the gradient-ray scaling factor into
 the ratio of transformed valuations. -/
theorem gradientRatio_power
    (a b σ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (b / a) ^ (σ - 1)⁻¹ =
      a ^ aggregationExponent σ / b ^ aggregationExponent σ := by
  rw [inverseGradientExponent,
    Real.rpow_neg (div_nonneg hb.le ha.le),
    Real.div_rpow hb.le ha.le]
  have hap : 0 < a ^ aggregationExponent σ :=
    Real.rpow_pos_of_pos ha _
  have hbp : 0 < b ^ aggregationExponent σ :=
    Real.rpow_pos_of_pos hb _
  field_simp [ne_of_gt hap, ne_of_gt hbp]

/-! ## First-Order Conditions and Input Rays -/

/-- BBS2026-AUX39: Two tasks satisfying the same weighted
marginal-productivity condition have proportional input bundles.
Dependencies: AUX36, AUX38. -/
theorem firstOrder_implies_proportional
    {J : ℕ}
    (Ψ : InferenceTechnology J)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (hstrict : StrictlyConcaveTechnology Ψ)
    (hd : DifferentiableInference Ψ)
    (x y : AmbientTokens J)
    (hx : ∀ j, 0 < x j)
    (hy : ∀ j, 0 < y j)
    (a b : ℝ)
    (ha : 0 < a)
    (hb : 0 < b)
    (lam : AmbientTokens J)
    (hleft : a • inferenceGradient Ψ x = lam)
    (hright : b • inferenceGradient Ψ y = lam) :
    x = (a ^ aggregationExponent σ /
      b ^ aggregationExponent σ) • y := by
  have hg : inferenceGradient Ψ x =
      (b / a) • inferenceGradient Ψ y := by
    funext j
    have hj := congrFun (hleft.trans hright.symm) j
    change a * inferenceGradient Ψ x j =
      b * inferenceGradient Ψ y j at hj
    change inferenceGradient Ψ x j =
      (b / a) * inferenceGradient Ψ y j
    calc
      inferenceGradient Ψ x j =
          (a * inferenceGradient Ψ x j) / a := by
        apply (eq_div_iff (ne_of_gt ha)).2
        exact mul_comm _ _
      _ = (b / a) * inferenceGradient Ψ y j := by
        rw [hj]
        ring
  have hray := inferenceGradient_ray_correspondence
    Ψ σ hσ hhom hstrict hd x y hx hy
    (b / a) (div_pos hb ha) hg
  rw [gradientRatio_power a b σ ha hb] at hray
  exact hray

/-! ## Allocation First-Order Conditions -/

/-- Interior first-order conditions on positive-valuation tasks,
with zero allocation on zero-valuation tasks, almost everywhere.
This predicate does not assert that every optimum satisfies it. -/
def AllocationFOC {J : ℕ}
    (Ψ : InferenceTechnology J)
    (w : BuyerType)
    (x : InferenceAllocation J)
    (lam : AmbientTokens J) : Prop :=
  ∀ᵐ i ∂taskMeasure,
    (0 < taskValue w i →
      (∀ j, 0 < (taskTokens x i).val j) ∧
      taskValue w i •
        inferenceGradient Ψ (taskTokens x i).val = lam) ∧
    (taskValue w i = 0 →
      ∀ j, (taskTokens x i).val j = 0)

/-! ## Existence of a Common Input Vector -/

/-- BBS2026-AUX40: First-order conditions imply a common input
vector d with x(i) = w(i)^p d almost everywhere. -/
theorem firstOrder_commonVector
    {J : ℕ}
    (Ψ : InferenceTechnology J)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (hstrict : StrictlyConcaveTechnology Ψ)
    (hd : DifferentiableInference Ψ)
    (w : BuyerType)
    (x : InferenceAllocation J)
    (lam : AmbientTokens J)
    (hM : 0 < typeMoment w σ)
    (hFOC : AllocationFOC Ψ w x lam) :
    ∃ d : AmbientTokens J,
      ∀ᵐ i ∂taskMeasure,
        ∀ j : Fin J,
          (taskTokens x i).val j =
            taskValue w i ^ aggregationExponent σ * d j := by
  classical
  unfold AllocationFOC at hFOC
  -- Select a positive-valuation reference task.
  have href : ∃ k : ℝ,
      0 < taskValue w k ∧
      (∀ j, 0 < (taskTokens x k).val j) ∧
      taskValue w k •
        inferenceGradient Ψ (taskTokens x k).val = lam := by
    by_contra hn
    have hzero : ∀ᵐ i ∂taskMeasure, taskValue w i = 0 := by
      filter_upwards [hFOC] with i hi
      by_contra hne
      have hip : 0 < taskValue w i :=
        lt_of_le_of_ne (taskValue_nonneg w i) (Ne.symm hne)
      exact hn ⟨i, hip, (hi.1 hip).1, (hi.1 hip).2⟩
    have hzeroPower :
        (fun i : ℝ => Real.rpow (taskValue w i)
          (aggregationExponent σ)) =ᵐ[taskMeasure]
        (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [hzero] with i hi
      change Real.rpow (taskValue w i) (aggregationExponent σ) = 0
      rw [hi, Real.rpow_eq_pow,
        Real.zero_rpow (ne_of_gt (aggregationExponent_pos σ hσ))]
    have hMzero : typeMoment w σ = 0 := by
      unfold typeMoment
      calc
        (∫ i, Real.rpow (taskValue w i)
          (aggregationExponent σ) ∂taskMeasure) =
            ∫ _ : ℝ, (0 : ℝ) ∂taskMeasure :=
          integral_congr_ae hzeroPower
        _ = 0 := by simp
    exact (ne_of_gt hM) hMzero
  obtain ⟨k, hk, hkInterior, hkFOC⟩ := href
  -- Construct the common input vector.
  let d : AmbientTokens J := fun j =>
    (taskTokens x k).val j / taskValue w k ^ aggregationExponent σ
  refine ⟨d, ?_⟩
  filter_upwards [hFOC] with i hi
  intro j
  by_cases hip : 0 < taskValue w i
  · have hray := firstOrder_implies_proportional
      Ψ σ hσ hhom hstrict hd
      (taskTokens x i).val (taskTokens x k).val
      (hi.1 hip).1 hkInterior
      (taskValue w i) (taskValue w k) hip hk lam
      (hi.1 hip).2 hkFOC
    calc
      (taskTokens x i).val j =
          (taskValue w i ^ aggregationExponent σ /
            taskValue w k ^ aggregationExponent σ) *
            (taskTokens x k).val j := congrFun hray j
      _ = taskValue w i ^ aggregationExponent σ * d j := by
        dsimp [d]
        ring
  · have hiz : taskValue w i = 0 :=
      le_antisymm (le_of_not_gt hip) (taskValue_nonneg w i)
    rw [hi.2 hiz j, hiz,
      Real.zero_rpow (ne_of_gt (aggregationExponent_pos σ hσ)),
      zero_mul]

/-! ## Identification from Budget Constraints -/

/-- BBS2026-AUX41: The budget constraints determine the common
input vector uniquely: d = X / M(w). -/
theorem commonVector_identified
    {J : ℕ}
    (w : BuyerType)
    (σ : ℝ)
    (x : InferenceAllocation J)
    (X : TokenVector J)
    (d : AmbientTokens J)
    (hM : 0 < typeMoment w σ)
    (hfeas : BudgetFeasible x X)
    (hcommon : ∀ᵐ i ∂taskMeasure,
      ∀ j : Fin J,
        (taskTokens x i).val j =
          taskValue w i ^ aggregationExponent σ * d j) :
    ∀ j : Fin J, d j = X.val j / typeMoment w σ := by
  intro j
  have heq :
      (fun i : ℝ => (taskTokens x i).val j) =ᵐ[taskMeasure]
      (fun i : ℝ => taskValue w i ^ aggregationExponent σ * d j) := by
    filter_upwards [hcommon] with i hi
    exact hi j
  have hcalc : totalInference x j = typeMoment w σ * d j := by
    unfold totalInference
    calc
      (∫ i, (taskTokens x i).val j ∂taskMeasure) =
          ∫ i, taskValue w i ^ aggregationExponent σ * d j ∂taskMeasure :=
        integral_congr_ae heq
      _ = typeMoment w σ * d j := by
        rw [integral_mul_const]
        simp only [typeMoment, Real.rpow_eq_pow]
  apply (eq_div_iff (ne_of_gt hM)).2
  calc
    d j * typeMoment w σ = typeMoment w σ * d j := mul_comm _ _
    _ = totalInference x j := hcalc.symm
    _ = X.val j := hfeas.2 j

/-! ## Derivation of the Proportional Allocation -/

/-- BBS2026-AUX42: Every budget-feasible allocation satisfying
AllocationFOC agrees almost everywhere with the proportional
allocation. This is the authors' allocation derivation in
Proposition 2; optimality is not yet asserted. -/
theorem firstOrder_implies_proportionalAllocation
    {J : ℕ}
    (Ψ : InferenceTechnology J)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (hstrict : StrictlyConcaveTechnology Ψ)
    (hd : DifferentiableInference Ψ)
    (w : BuyerType)
    (x : InferenceAllocation J)
    (X : TokenVector J)
    (lam : AmbientTokens J)
    (hM : 0 < typeMoment w σ)
    (hfeas : BudgetFeasible x X)
    (hFOC : AllocationFOC Ψ w x lam) :
    taskTokens x =ᵐ[taskMeasure]
      taskTokens (proportionalAllocation w σ X) := by
  obtain ⟨d, hcommon⟩ := firstOrder_commonVector
    Ψ σ hσ hhom hstrict hd w x lam hM hFOC
  have hdX := commonVector_identified w σ x X d hM hfeas hcommon
  filter_upwards [hcommon] with i hi
  apply Subtype.ext
  funext j
  rw [hi j, hdX j, taskTokens_proportional_coord w σ hσ X i j]
  unfold normalizedWeight
  rw [Real.rpow_eq_pow]
  ring

end

end BBS2026

-- Declaration verification
#check BBS2026.inverseGradientExponent
#check BBS2026.gradientRatio_power
#check BBS2026.firstOrder_implies_proportional
#check BBS2026.AllocationFOC
#check BBS2026.firstOrder_commonVector
#check BBS2026.commonVector_identified
#check BBS2026.firstOrder_implies_proportionalAllocation

-- Axiomatic dependency audit
#print axioms BBS2026.inverseGradientExponent
#print axioms BBS2026.gradientRatio_power
#print axioms BBS2026.firstOrder_implies_proportional
#print axioms BBS2026.firstOrder_commonVector
#print axioms BBS2026.commonVector_identified
#print axioms BBS2026.firstOrder_implies_proportionalAllocation
