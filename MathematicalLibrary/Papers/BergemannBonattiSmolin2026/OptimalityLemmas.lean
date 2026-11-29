import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.FirstOrderLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.PayoffLemmas

/-!
# Module 11: Optimality Lemmas

Bergemann, Bonatti and Smolin (2026), Menu Pricing of Large Language Models.
Source: Appendix A, proof of Proposition 2, pp. 32–33.
Research track: PROP02 (original first-order-condition argument).

This module verifies the candidate's marginal-productivity conditions
and proves sufficiency using supporting hyperplanes and budget feasibility.
The final candidate theorem assumes a positive type moment and interior
aggregate inference budgets. Boundary budgets are handled separately.
-/

open MeasureTheory
open scoped BigOperators

namespace BBS2026

noncomputable section

/-- BBS2026-AUX43: The normalized weight cancels the task valuation
    in the homogeneous marginal-productivity expression. -/
theorem normalizedWeight_marginal_identity
    (w : BuyerType) (σ : ℝ) (hσ : ValidSigma σ)
    (hM : 0 < typeMoment w σ) (i : ℝ)
    (hi : 0 < taskValue w i) :
    taskValue w i * normalizedWeight w σ i ^ (σ - 1) =
      aggregateType w σ := by
  have hp : aggregationExponent σ * (σ - 1) = -1 := by
    unfold aggregationExponent
    field_simp [ne_of_gt (sub_pos.mpr hσ.2)] <;> ring
  change taskValue w i *
    (taskValue w i ^ aggregationExponent σ / typeMoment w σ) ^ (σ - 1) =
      typeMoment w σ ^ (1 - σ)
  rw [Real.div_rpow (Real.rpow_nonneg hi.le _) hM.le,
    ← Real.rpow_mul hi.le, hp, Real.rpow_neg_one,
    show σ - 1 = -(1 - σ) by ring, Real.rpow_neg hM.le]
  have hpow : 0 < typeMoment w σ ^ (1 - σ) := Real.rpow_pos_of_pos hM _
  field_simp [ne_of_gt hi, ne_of_gt hpow] <;> ring

/-- The ambient extension agrees with the technology on admissible tokens. -/
theorem ambientInference_eq_token {J : ℕ}
    (Ψ : InferenceTechnology J) (x : TokenVector J) :
    ambientInference Ψ x.val = Ψ x := by
  have hx : clampTokens x.val = x := by
    apply Subtype.ext
    funext j
    exact max_eq_left (x.property j)
  unfold ambientInference
  rw [hx]

/-- BBS2026-AUX44: Weak supporting-hyperplane inequality, including equality. -/
theorem ambientInference_support {J : ℕ}
    (Ψ : InferenceTechnology J)
    (hstrict : StrictlyConcaveTechnology Ψ) (hd : DifferentiableInference Ψ)
    (x y : AmbientTokens J) (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 ≤ y j) :
    ambientInference Ψ y - ambientInference Ψ x ≤
      inferenceDifferential Ψ x (y - x) := by
  by_cases h : x = y
  · subst y
    simp
  · exact (ambientInference_strict_support Ψ hstrict hd x y hx hy h).le

/-- BBS2026-AUX45: Monotonicity and the supporting inequality imply
    nonnegative marginal productivities at interior inputs. -/
theorem inferenceGradient_nonneg {J : ℕ}
    (Ψ : InferenceTechnology J) (hmono : MonotoneTechnology Ψ)
    (hstrict : StrictlyConcaveTechnology Ψ) (hd : DifferentiableInference Ψ)
    (X : TokenVector J) (hX : ∀ j, 0 < X.val j) (j : Fin J) :
    0 ≤ inferenceGradient Ψ X.val j := by
  let y : AmbientTokens J := X.val + tokenBasis j
  have hb : ∀ k : Fin J, 0 ≤ tokenBasis j k := by
    intro k
    unfold tokenBasis
    split <;> norm_num
  have hy : ∀ k : Fin J, 0 ≤ y k := by
    intro k
    change 0 ≤ X.val k + tokenBasis j k
    exact add_nonneg (X.property k) (hb k)
  have hle : TokenLE X (clampTokens y) := by
    intro k
    change X.val k ≤ max (y k) 0
    apply le_trans _ (le_max_left _ _)
    change X.val k ≤ X.val k + tokenBasis j k
    exact le_add_of_nonneg_right (hb k)
  have hgain : ambientInference Ψ X.val ≤ ambientInference Ψ y := by
    rw [ambientInference_eq_token]
    exact hmono X (clampTokens y) hle
  have hs := ambientInference_support Ψ hstrict hd X.val y hX hy
  have hdiff : y - X.val = tokenBasis j := by
    funext k
    change X.val k + tokenBasis j k - X.val k = tokenBasis j k
    ring
  rw [hdiff] at hs
  exact le_trans (sub_nonneg.mpr hgain) hs

/-- BBS2026-AUX46: The proportional allocation satisfies the authors'
    first-order conditions on positive-valuation tasks, with zero inputs
    on zero-valuation tasks. -/
theorem proportionalAllocation_firstOrder {J : ℕ}
    (Ψ : InferenceTechnology J) (σ : ℝ) (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ) (hd : DifferentiableInference Ψ)
    (w : BuyerType) (hM : 0 < typeMoment w σ)
    (X : TokenVector J) (hX : ∀ j, 0 < X.val j) :
    AllocationFOC Ψ w (proportionalAllocation w σ X)
      (aggregateType w σ • inferenceGradient Ψ X.val) := by
  unfold AllocationFOC
  apply Filter.Eventually.of_forall
  intro i
  constructor
  · intro hi
    have ha : 0 < normalizedWeight w σ i := by
      unfold normalizedWeight
      exact div_pos (Real.rpow_pos_of_pos hi _) hM
    have hvec : (taskTokens (proportionalAllocation w σ X) i).val =
        normalizedWeight w σ i • X.val := by
      funext j
      exact taskTokens_proportional_coord w σ hσ X i j
    constructor
    · intro j
      rw [taskTokens_proportional_coord w σ hσ X i j]
      exact mul_pos ha (hX j)
    · rw [hvec, inferenceGradient_homogeneous Ψ σ hhom hd
        (normalizedWeight w σ i) ha X.val hX, smul_smul,
        normalizedWeight_marginal_identity w σ hσ hM i hi]
  · intro hi j
    rw [taskTokens_proportional_coord w σ hσ X i j]
    unfold normalizedWeight
    rw [hi, Real.rpow_eq_pow,
      Real.zero_rpow (ne_of_gt (aggregationExponent_pos σ hσ)), zero_div, zero_mul]

/-- BBS2026-AUX47: Pointwise sufficiency of the first-order conditions.
    The multiplier is assumed nonnegative, so the inequality remains valid
    on tasks of zero valuation. -/
theorem firstOrder_pointwise_bound {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (hstrict : StrictlyConcaveTechnology Ψ) (hd : DifferentiableInference Ψ)
    (w : BuyerType) (x y : InferenceAllocation J) (Z : TokenVector K)
    (hΦ : 0 ≤ Φ Z) (lam : AmbientTokens J) (hlam : ∀ j, 0 ≤ lam j)
    (hFOC : AllocationFOC Ψ w x lam) :
    ∀ᵐ i ∂taskMeasure,
      taskPayoff Ψ Φ w y Z i - taskPayoff Ψ Φ w x Z i ≤
        (∑ j : Fin J, ((taskTokens y i).val j - (taskTokens x i).val j) * lam j) * Φ Z := by
  unfold AllocationFOC at hFOC
  filter_upwards [hFOC] with i hi
  by_cases hw : 0 < taskValue w i
  · have hs := ambientInference_support Ψ hstrict hd
        (taskTokens x i).val (taskTokens y i).val (hi.1 hw).1
        (taskTokens y i).property
    rw [ambientInference_eq_token, ambientInference_eq_token,
      inferenceDifferential_eq_sum] at hs
    have hweighted := mul_le_mul_of_nonneg_left hs hw.le
    rw [Finset.mul_sum] at hweighted
    have hsum :
        (∑ j : Fin J, taskValue w i *
          (((taskTokens y i).val - (taskTokens x i).val) j *
            inferenceGradient Ψ (taskTokens x i).val j)) =
        ∑ j : Fin J, ((taskTokens y i).val j - (taskTokens x i).val j) * lam j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hg := congrFun (hi.1 hw).2 j
      change taskValue w i * inferenceGradient Ψ (taskTokens x i).val j = lam j at hg
      change taskValue w i * (((taskTokens y i).val j - (taskTokens x i).val j) *
        inferenceGradient Ψ (taskTokens x i).val j) = _
      rw [← hg]
      ring
    rw [hsum] at hweighted
    have hfinal := mul_le_mul_of_nonneg_right hweighted hΦ
    unfold taskPayoff gain
    calc
      taskValue w i * (Ψ (taskTokens y i) * Φ Z) -
          taskValue w i * (Ψ (taskTokens x i) * Φ Z) =
        (taskValue w i * (Ψ (taskTokens y i) - Ψ (taskTokens x i))) * Φ Z := by ring
      _ ≤ _ := hfinal
  · have hz : taskValue w i = 0 :=
      le_antisymm (le_of_not_gt hw) (taskValue_nonneg w i)
    have hsum : 0 ≤ ∑ j : Fin J,
        ((taskTokens y i).val j - (taskTokens x i).val j) * lam j := by
      apply Finset.sum_nonneg
      intro j hj
      rw [hi.2 hz j, sub_zero]
      exact mul_nonneg ((taskTokens y i).property j) (hlam j)
    unfold taskPayoff
    rw [hz, zero_mul, zero_mul, sub_self]
    exact mul_nonneg hsum hΦ

/-- BBS2026-AUX48: First-order conditions with nonnegative multipliers
    suffice for global optimality among admissible allocations. -/
theorem firstOrder_budgetOptimal {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (hstrict : StrictlyConcaveTechnology Ψ) (hd : DifferentiableInference Ψ)
    (w : BuyerType) (x : InferenceAllocation J) (X : TokenVector J)
    (Z : TokenVector K) (hΦ : 0 ≤ Φ Z)
    (lam : AmbientTokens J) (hlam : ∀ j, 0 ≤ lam j)
    (hx : AdmissibleAllocation Ψ Φ w x X Z)
    (hFOC : AllocationFOC Ψ w x lam) : IsBudgetOptimal Ψ Φ w x X Z := by
  refine ⟨hx, ?_⟩
  intro y hy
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
        intro j hj
        dsimp [f]
        rw [integral_mul_const, integral_sub (hy.1.1 j) (hx.1.1 j)]
        change (totalInference y j - totalInference x j) * lam j = 0
        rw [hy.1.2 j, hx.1.2 j, sub_self, zero_mul]
  have hp : (fun i => taskPayoff Ψ Φ w y Z i - taskPayoff Ψ Φ w x Z i)
      ≤ᵐ[taskMeasure] (fun i => (∑ j : Fin J, f j i) * Φ Z) :=
    firstOrder_pointwise_bound Ψ Φ hstrict hd w x y Z hΦ lam hlam hFOC
  have hb := integral_mono_ae (hy.2.sub hx.2) (hsum.mul_const (Φ Z)) hp
  -- Expose pointwise subtraction before applying integral_sub.
  change (∫ i, taskPayoff Ψ Φ w y Z i - taskPayoff Ψ Φ w x Z i ∂taskMeasure) ≤
    (∫ i, (∑ j : Fin J, f j i) * Φ Z ∂taskMeasure) at hb
  rw [integral_sub hy.2 hx.2, integral_mul_const, hzero, zero_mul] at hb
  exact sub_nonpos.mp hb

/-- BBS2026-AUX49: The proportional allocation is globally optimal for
    a positive type moment and interior aggregate inference budgets. -/
theorem proportionalAllocation_budgetOptimal_interior {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : ValidSigma σ) (hhom : HomogeneousInference Ψ σ)
    (hmono : MonotoneTechnology Ψ) (hstrict : StrictlyConcaveTechnology Ψ)
    (hd : DifferentiableInference Ψ) (w : BuyerType) (hw : MeasurableBuyer w)
    (hM : 0 < typeMoment w σ) (X : TokenVector J) (hX : ∀ j, 0 < X.val j)
    (Z : TokenVector K) (hΦ : 0 ≤ Φ Z) :
    IsBudgetOptimal Ψ Φ w (proportionalAllocation w σ X) X Z := by
  let lam : AmbientTokens J := aggregateType w σ • inferenceGradient Ψ X.val
  have hlam : ∀ j, 0 ≤ lam j := by
    intro j
    change 0 ≤ aggregateType w σ * inferenceGradient Ψ X.val j
    exact mul_nonneg (Real.rpow_nonneg hM.le _)
      (inferenceGradient_nonneg Ψ hmono hstrict hd X hX j)
  exact firstOrder_budgetOptimal Ψ Φ hstrict hd w _ X Z hΦ lam hlam
    (proportionalAllocation_admissible Ψ Φ σ hσ hhom w hw hM X Z)
    (proportionalAllocation_firstOrder Ψ σ hσ hhom hd w hM X hX)

end
end BBS2026

#print axioms BBS2026.normalizedWeight_marginal_identity
#print axioms BBS2026.ambientInference_eq_token
#print axioms BBS2026.ambientInference_support
#print axioms BBS2026.inferenceGradient_nonneg
#print axioms BBS2026.proportionalAllocation_firstOrder
#print axioms BBS2026.firstOrder_pointwise_bound
#print axioms BBS2026.firstOrder_budgetOptimal
#print axioms BBS2026.proportionalAllocation_budgetOptimal_interior
