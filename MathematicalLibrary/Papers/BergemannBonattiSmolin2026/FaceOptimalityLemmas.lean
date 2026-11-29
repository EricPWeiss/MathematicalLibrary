import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.FaceSupportLemmas

/-!
# Module 14: Global optimality on budget faces

Bergemann, Bonatti and Smolin (2026), Menu Pricing of Large Language Models.
Track PROP02: Appendix A, proof of Proposition 2, pp. 32–33.

Supplementary boundary argument. Transport a supporting price at the
aggregate budget along positive rays using homogeneity, then integrate
the resulting pointwise inequality. No differentiability on faces is
assumed. The original interior FOC proof remains in OptimalityLemmas.
-/

open MeasureTheory
open scoped BigOperators

namespace BBS2026
noncomputable section

/-- AUX65: A supporting vector at X rescales by r^(σ-1) at rX,
    for comparison inputs on the same budget face. -/
theorem budgetFace_support_scaled {J : ℕ}
    (Ψ : InferenceTechnology J) (σ : ℝ)
    (hhom : HomogeneousInference Ψ σ)
    (X : TokenVector J) (g : AmbientTokens J)
    (hsupport : ∀ y : TokenVector J, OnBudgetFace X y →
      Ψ y - Ψ X ≤ ∑ j : Fin J, (y.val j - X.val j) * g j)
    (r : ℝ) (hr : 0 < r) (y : TokenVector J) (hy : OnBudgetFace X y) :
    Ψ y - Ψ (scaleTokens r hr.le X) ≤
      r ^ (σ - 1) * (∑ j : Fin J, (y.val j - r * X.val j) * g j) := by
  let t : TokenVector J := scaleTokens r⁻¹ (inv_nonneg.mpr hr.le) y
  have ht : OnBudgetFace X t := by
    intro j hj
    change r⁻¹ * y.val j = 0
    rw [hy j hj, mul_zero]
  have hscale : scaleTokens r hr.le t = y := by
    apply Subtype.ext
    funext j
    change r * (r⁻¹ * y.val j) = y.val j
    field_simp [ne_of_gt hr] <;> ring
  have hhom_y : Ψ y = r ^ σ * Ψ t := by
    calc
      Ψ y = Ψ (scaleTokens r hr.le t) := congrArg Ψ hscale.symm
      _ = r ^ σ * Ψ t := hhom r hr t
  have hhom_X : Ψ (scaleTokens r hr.le X) = r ^ σ * Ψ X :=
    hhom r hr X
  have hpow : r ^ (σ - 1) * r = r ^ σ := by
    calc
      r ^ (σ - 1) * r = r ^ (σ - 1) * r ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = r ^ σ := by
        rw [← Real.rpow_add hr, show σ - 1 + 1 = σ by ring]
  have hsum : r * (∑ j : Fin J, (t.val j - X.val j) * g j) =
      ∑ j : Fin J, (y.val j - r * X.val j) * g j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change r * ((r⁻¹ * y.val j - X.val j) * g j) = _
    field_simp [ne_of_gt hr] <;> ring
  calc
    Ψ y - Ψ (scaleTokens r hr.le X) = r ^ σ * (Ψ t - Ψ X) := by
      rw [hhom_y, hhom_X]
      ring
    _ ≤ r ^ σ * (∑ j : Fin J, (t.val j - X.val j) * g j) :=
      mul_le_mul_of_nonneg_left (hsupport t ht) (Real.rpow_nonneg hr.le _)
    _ = r ^ (σ - 1) * (∑ j : Fin J, (y.val j - r * X.val j) * g j) := by
      rw [← hsum, ← mul_assoc, hpow]

/-- AUX66: The same supporting multiplier applies to all positive-value
    tasks. For zero-value tasks use zero candidate inputs and nonnegativity
    of the supporting vector. -/
theorem faceSupport_pointwise_bound {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ) (hhom : HomogeneousInference Ψ σ)
    (w : BuyerType) (hM : 0 < typeMoment w σ)
    (X : TokenVector J) (Z : TokenVector K) (hΦ : 0 ≤ Φ Z)
    (g : AmbientTokens J) (hg : ∀ j, 0 ≤ g j)
    (hsupport : ∀ y : TokenVector J, OnBudgetFace X y →
      Ψ y - Ψ X ≤ ∑ j : Fin J, (y.val j - X.val j) * g j)
    (y : InferenceAllocation J) (hy : BudgetFeasible y X) :
    ∀ᵐ i ∂taskMeasure,
      taskPayoff Ψ Φ w y Z i -
          taskPayoff Ψ Φ w (proportionalAllocation w σ X) Z i ≤
        (∑ j : Fin J, ((taskTokens y i).val j -
          (taskTokens (proportionalAllocation w σ X) i).val j) *
            (aggregateType w σ * g j)) * Φ Z := by
  filter_upwards [budgetFeasible_onFace_ae y X hy] with i hi
  by_cases hw : 0 < taskValue w i
  · have ha : 0 < normalizedWeight w σ i := by
      unfold normalizedWeight
      exact div_pos (Real.rpow_pos_of_pos hw _) hM
    have htoken : taskTokens (proportionalAllocation w σ X) i =
        scaleTokens (normalizedWeight w σ i) ha.le X := by
      apply Subtype.ext
      funext j
      exact taskTokens_proportional_coord w σ hσ X i j
    have hs : Ψ (taskTokens y i) -
        Ψ (taskTokens (proportionalAllocation w σ X) i) ≤
        normalizedWeight w σ i ^ (σ - 1) *
          (∑ j : Fin J, ((taskTokens y i).val j -
            (taskTokens (proportionalAllocation w σ X) i).val j) * g j) := by
      rw [htoken]
      exact budgetFace_support_scaled Ψ σ hhom X g hsupport
        (normalizedWeight w σ i) ha (taskTokens y i) hi
    have hweighted := mul_le_mul_of_nonneg_left hs hw.le
    rw [← mul_assoc, normalizedWeight_marginal_identity w σ hσ hM i hw,
      Finset.mul_sum] at hweighted
    have hsum : (∑ j : Fin J, aggregateType w σ *
        (((taskTokens y i).val j -
          (taskTokens (proportionalAllocation w σ X) i).val j) * g j)) =
        ∑ j : Fin J, ((taskTokens y i).val j -
          (taskTokens (proportionalAllocation w σ X) i).val j) *
            (aggregateType w σ * g j) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum] at hweighted
    have hfinal := mul_le_mul_of_nonneg_right hweighted hΦ
    unfold taskPayoff gain
    calc
      taskValue w i * (Ψ (taskTokens y i) * Φ Z) -
          taskValue w i * (Ψ (taskTokens (proportionalAllocation w σ X) i) * Φ Z) =
        (taskValue w i * (Ψ (taskTokens y i) -
          Ψ (taskTokens (proportionalAllocation w σ X) i))) * Φ Z := by ring
      _ ≤ _ := hfinal
  · have hz : taskValue w i = 0 :=
      le_antisymm (le_of_not_gt hw) (taskValue_nonneg w i)
    have hcoord (j : Fin J) :
        (taskTokens (proportionalAllocation w σ X) i).val j = 0 := by
      rw [taskTokens_proportional_coord w σ hσ X i j]
      unfold normalizedWeight
      rw [hz, Real.rpow_eq_pow,
        Real.zero_rpow (ne_of_gt (aggregationExponent_pos σ hσ)), zero_div, zero_mul]
    have htheta : 0 ≤ aggregateType w σ := Real.rpow_nonneg hM.le _
    have hsum : 0 ≤ ∑ j : Fin J, ((taskTokens y i).val j -
        (taskTokens (proportionalAllocation w σ X) i).val j) *
          (aggregateType w σ * g j) := by
      apply Finset.sum_nonneg
      intro j _
      rw [hcoord j, sub_zero]
      exact mul_nonneg ((taskTokens y i).property j) (mul_nonneg htheta (hg j))
    unfold taskPayoff
    rw [hz, zero_mul, zero_mul, sub_self]
    exact mul_nonneg hsum hΦ

/-- AUX67: Integrate any common-price bound over equally feasible allocations.
    This isolates the integration argument of AUX48 from differentiability. -/
theorem commonPrice_aggregate_bound {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (w : BuyerType) (x y : InferenceAllocation J) (X : TokenVector J)
    (Z : TokenVector K) (lam : AmbientTokens J)
    (hx : AdmissibleAllocation Ψ Φ w x X Z)
    (hy : AdmissibleAllocation Ψ Φ w y X Z)
    (hp : ∀ᵐ i ∂taskMeasure,
      taskPayoff Ψ Φ w y Z i - taskPayoff Ψ Φ w x Z i ≤
        (∑ j : Fin J, ((taskTokens y i).val j -
          (taskTokens x i).val j) * lam j) * Φ Z) :
    aggregatePayoff Ψ Φ w y Z ≤ aggregatePayoff Ψ Φ w x Z := by
  let f : Fin J → ℝ → ℝ := fun j i =>
    ((taskTokens y i).val j - (taskTokens x i).val j) * lam j
  have hf : ∀ j : Fin J, Integrable (f j) taskMeasure := by
    intro j
    exact ((hy.1.1 j).sub (hx.1.1 j)).mul_const (lam j)
  have hsum : Integrable (fun i : ℝ => ∑ j : Fin J, f j i) taskMeasure :=
    integrable_finsetSum Finset.univ (fun j _ => hf j)
  have hzero : (∫ i, ∑ j : Fin J, f j i ∂taskMeasure) = 0 := by
    calc
      (∫ i, ∑ j : Fin J, f j i ∂taskMeasure) =
          ∑ j : Fin J, ∫ i, f j i ∂taskMeasure :=
        integral_finsetSum Finset.univ (fun j _ => hf j)
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        dsimp [f]
        rw [integral_mul_const, integral_sub (hy.1.1 j) (hx.1.1 j)]
        change (totalInference y j - totalInference x j) * lam j = 0
        rw [hy.1.2 j, hx.1.2 j, sub_self, zero_mul]
  have hp' : (fun i => taskPayoff Ψ Φ w y Z i - taskPayoff Ψ Φ w x Z i)
      ≤ᵐ[taskMeasure] (fun i => (∑ j : Fin J, f j i) * Φ Z) := hp
  have hb := integral_mono_ae (hy.2.sub hx.2) (hsum.mul_const (Φ Z)) hp'
  change (∫ i, taskPayoff Ψ Φ w y Z i - taskPayoff Ψ Φ w x Z i ∂taskMeasure) ≤
    (∫ i, (∑ j : Fin J, f j i) * Φ Z ∂taskMeasure) at hb
  rw [integral_sub hy.2 hx.2, integral_mul_const, hzero, zero_mul] at hb
  exact sub_nonpos.mp hb

/-- AUX68: For any aggregate inference budget, including boundary budgets,
    the proportional allocation is globally optimal when the type moment
    is positive. No differentiability hypothesis is needed in this
    supplementary supporting-price certificate. -/
theorem proportionalAllocation_budgetOptimal_face {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ) (hhom : HomogeneousInference Ψ σ)
    (hmono : MonotoneTechnology Ψ) (hstrict : StrictlyConcaveTechnology Ψ)
    (w : BuyerType) (hw : MeasurableBuyer w) (hM : 0 < typeMoment w σ)
    (X : TokenVector J) (Z : TokenVector K) (hΦ : 0 ≤ Φ Z) :
    IsBudgetOptimal Ψ Φ w (proportionalAllocation w σ X) X Z := by
  obtain ⟨g, hg, hs⟩ := exists_budgetFace_support Ψ hmono hstrict X
  have hx := proportionalAllocation_admissible Ψ Φ σ hσ hhom w hw hM X Z
  refine ⟨hx, ?_⟩
  intro y hy
  let lam : AmbientTokens J := fun j => aggregateType w σ * g j
  exact commonPrice_aggregate_bound Ψ Φ w _ y X Z lam hx hy
    (faceSupport_pointwise_bound Ψ Φ σ hσ hhom w hM X Z hΦ g hg hs y hy.1)

end
end BBS2026

#print axioms BBS2026.budgetFace_support_scaled
#print axioms BBS2026.faceSupport_pointwise_bound
#print axioms BBS2026.commonPrice_aggregate_bound
#print axioms BBS2026.proportionalAllocation_budgetOptimal_face
