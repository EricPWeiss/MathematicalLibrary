import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# BBS2026 — Lemma 3, Part A: Production cost scaling

Source: Bergemann, Bonatti and Smolin (2026), Menu Pricing of Large
Language Models, Section 5.1, Assumption 1 and Lemma 3 (pp. 15–16),
Appendix A, proof of Lemma 3 (pp. 37–38), arXiv:2502.07736v2.

Purpose: provide model-specific cost functions for the subsequent
Cournot and competing-menu duopoly models.

This module proves the power-cost identity by joint scaling, an
alternative to the appendix's separate unit-input cost calculation.
Existence of a unit-quality minimizer is an explicit hypothesis here;
it is NOT established by this module. No global joint strict concavity
or differentiability is assumed. Fine-tuning homogeneity is expressed
using the same predicate as inference homogeneity, since both
technology types are functions from TokenVector to real numbers.
-/

open scoped BigOperators

namespace BBS2026
noncomputable section

/-- COST-D01: Linear cost of a nonnegative token vector. -/
def tokenCost {n : ℕ} (c : Fin n → ℝ) (x : TokenVector n) : ℝ :=
  ∑ j : Fin n, c j * x.val j

/-- COST-D02: Total inference and fine-tuning expenditure. -/
def bundleCost {J K : ℕ} (c : Fin J → ℝ) (ĉ : Fin K → ℝ)
    (X : TokenVector J) (Z : TokenVector K) : ℝ :=
  tokenCost c X + tokenCost ĉ Z

/-- COST-D03: A least-cost bundle delivering exactly Q. -/
def IsQualityCostMinimizer {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (c : Fin J → ℝ) (ĉ : Fin K → ℝ) (Q : ℝ)
    (X : TokenVector J) (Z : TokenVector K) : Prop :=
  gain Ψ Φ X Z = Q ∧
    ∀ Y : TokenVector J, ∀ W : TokenVector K,
      gain Ψ Φ Y W = Q → bundleCost c ĉ X Z ≤ bundleCost c ĉ Y W

/-- COST-D04: The cost function is the infimum of feasible expenditures.
The existence of a minimizer will justify interpreting it as a minimum. -/
def attainableQualityCosts {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (c : Fin J → ℝ) (ĉ : Fin K → ℝ) (Q : ℝ) : Set ℝ :=
  {b | ∃ X : TokenVector J, ∃ Z : TokenVector K,
    gain Ψ Φ X Z = Q ∧ bundleCost c ĉ X Z = b}

def qualityCost {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (c : Fin J → ℝ) (ĉ : Fin K → ℝ) (Q : ℝ) : ℝ :=
  sInf (attainableQualityCosts Ψ Φ c ĉ Q)

/-- COST01: Nonnegative costs. -/
theorem tokenCost_nonneg {n : ℕ} (c : Fin n → ℝ)
    (hc : ∀ j, 0 ≤ c j) (x : TokenVector n) :
    0 ≤ tokenCost c x := by
  unfold tokenCost
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (x.property j))

/-- COST02: Linear costs are homogeneous of degree one. -/
theorem tokenCost_scale {n : ℕ} (c : Fin n → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (x : TokenVector n) :
    tokenCost c (scaleTokens a ha x) = a * tokenCost c x := by
  unfold tokenCost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change c j * (a * x.val j) = a * (c j * x.val j)
  ring

/-- COST03: Jointly scaling both token vectors scales expenditure. -/
theorem bundleCost_scale {J K : ℕ} (c : Fin J → ℝ) (ĉ : Fin K → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (X : TokenVector J) (Z : TokenVector K) :
    bundleCost c ĉ (scaleTokens a ha X) (scaleTokens a ha Z) =
      a * bundleCost c ĉ X Z := by
  unfold bundleCost
  rw [tokenCost_scale, tokenCost_scale, mul_add]

/-- COST04: The product technology is jointly homogeneous of degree σ + τ. -/
theorem gain_joint_scale {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ τ : ℝ) (hΨ : HomogeneousInference Ψ σ)
    (hΦ : HomogeneousInference Φ τ)
    (a : ℝ) (ha : 0 < a) (X : TokenVector J) (Z : TokenVector K) :
    gain Ψ Φ (scaleTokens a ha.le X) (scaleTokens a ha.le Z) =
      a ^ (σ + τ) * gain Ψ Φ X Z := by
  have hx : Ψ (scaleTokens a ha.le X) = a ^ σ * Ψ X := hΨ a ha X
  have hz : Φ (scaleTokens a ha.le Z) = a ^ τ * Φ Z := hΦ a ha Z
  unfold gain
  rw [hx, hz, Real.rpow_add ha]
  ring

/-- COST05: Positive scaling is invertible on the nonnegative orthant. -/
theorem scaleTokens_inv_cancel {n : ℕ} (a : ℝ) (ha : 0 < a)
    (x : TokenVector n) :
    scaleTokens a ha.le (scaleTokens a⁻¹ (inv_nonneg.mpr ha.le) x) = x := by
  apply Subtype.ext
  funext j
  change a * (a⁻¹ * x.val j) = x.val j
  field_simp [ne_of_gt ha] <;> ring

/-- COST06: A cost minimizer transports along positive rays.
This theorem is stated for arbitrary target quality q, not just q = 1. -/
theorem qualityCostMinimizer_scale {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ τ : ℝ) (hΨ : HomogeneousInference Ψ σ)
    (hΦ : HomogeneousInference Φ τ)
    (c : Fin J → ℝ) (ĉ : Fin K → ℝ)
    (q : ℝ) (X : TokenVector J) (Z : TokenVector K)
    (hopt : IsQualityCostMinimizer Ψ Φ c ĉ q X Z)
    (a : ℝ) (ha : 0 < a) :
    IsQualityCostMinimizer Ψ Φ c ĉ (a ^ (σ + τ) * q)
      (scaleTokens a ha.le X) (scaleTokens a ha.le Z) := by
  constructor
  · rw [gain_joint_scale Ψ Φ σ τ hΨ hΦ a ha X Z, hopt.1]
  · intro Y W hYW
    let Y₀ : TokenVector J := scaleTokens a⁻¹ (inv_nonneg.mpr ha.le) Y
    let W₀ : TokenVector K := scaleTokens a⁻¹ (inv_nonneg.mpr ha.le) W
    have hY : scaleTokens a ha.le Y₀ = Y := scaleTokens_inv_cancel a ha Y
    have hW : scaleTokens a ha.le W₀ = W := scaleTokens_inv_cancel a ha W
    have hg : a ^ (σ + τ) * gain Ψ Φ Y₀ W₀ = a ^ (σ + τ) * q := by
      calc
        a ^ (σ + τ) * gain Ψ Φ Y₀ W₀ =
            gain Ψ Φ (scaleTokens a ha.le Y₀) (scaleTokens a ha.le W₀) :=
          (gain_joint_scale Ψ Φ σ τ hΨ hΦ a ha Y₀ W₀).symm
        _ = gain Ψ Φ Y W := by rw [hY, hW]
        _ = a ^ (σ + τ) * q := hYW
    have hq : gain Ψ Φ Y₀ W₀ = q :=
      mul_left_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos ha (σ + τ))) hg
    calc
      bundleCost c ĉ (scaleTokens a ha.le X) (scaleTokens a ha.le Z) =
          a * bundleCost c ĉ X Z := bundleCost_scale c ĉ a ha.le X Z
      _ ≤ a * bundleCost c ĉ Y₀ W₀ :=
        mul_le_mul_of_nonneg_left (hopt.2 Y₀ W₀ hq) ha.le
      _ = bundleCost c ĉ (scaleTokens a ha.le Y₀) (scaleTokens a ha.le W₀) :=
        (bundleCost_scale c ĉ a ha.le Y₀ W₀).symm
      _ = bundleCost c ĉ Y W := by rw [hY, hW]

/-- COST07: An attained cost minimum equals the infimum defining C(q). -/
theorem qualityCost_eq_of_minimizer {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (c : Fin J → ℝ) (ĉ : Fin K → ℝ)
    (q : ℝ) (X : TokenVector J) (Z : TokenVector K)
    (hopt : IsQualityCostMinimizer Ψ Φ c ĉ q X Z) :
    qualityCost Ψ Φ c ĉ q = bundleCost c ĉ X Z := by
  have hleast : IsLeast (attainableQualityCosts Ψ Φ c ĉ q)
      (bundleCost c ĉ X Z) := by
    constructor
    · exact ⟨X, Z, hopt.1, rfl⟩
    · intro b hb
      obtain ⟨Y, W, hq, hc⟩ := hb
      exact (hopt.2 Y W hq).trans_eq hc
  unfold qualityCost
  exact hleast.csInf_eq

/-- COST08: Lemma 3's power law for positive qualities, conditional on
attainment at unit quality. The coefficient is the actual unit cost. -/
theorem qualityCost_power_of_unitMinimizer {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ τ : ℝ) (hδ : 0 < σ + τ)
    (hΨ : HomogeneousInference Ψ σ) (hΦ : HomogeneousInference Φ τ)
    (c : Fin J → ℝ) (ĉ : Fin K → ℝ)
    (X₀ : TokenVector J) (Z₀ : TokenVector K)
    (hunit : IsQualityCostMinimizer Ψ Φ c ĉ 1 X₀ Z₀)
    (Q : ℝ) (hQ : 0 < Q) :
    qualityCost Ψ Φ c ĉ Q =
      qualityCost Ψ Φ c ĉ 1 * Q ^ (1 / (σ + τ)) := by
  let a : ℝ := Q ^ (1 / (σ + τ))
  have ha : 0 < a := Real.rpow_pos_of_pos hQ _
  have hapow : a ^ (σ + τ) = Q := by
    change (Q ^ (1 / (σ + τ))) ^ (σ + τ) = Q
    rw [← Real.rpow_mul hQ.le,
      show (1 / (σ + τ)) * (σ + τ) = 1 by
        exact div_mul_cancel₀ 1 (ne_of_gt hδ), Real.rpow_one]
  have hopt := qualityCostMinimizer_scale Ψ Φ σ τ hΨ hΦ c ĉ 1 X₀ Z₀ hunit a ha
  rw [mul_one, hapow] at hopt
  calc
    qualityCost Ψ Φ c ĉ Q =
        bundleCost c ĉ (scaleTokens a ha.le X₀) (scaleTokens a ha.le Z₀) :=
      qualityCost_eq_of_minimizer Ψ Φ c ĉ Q _ _ hopt
    _ = a * bundleCost c ĉ X₀ Z₀ := bundleCost_scale c ĉ a ha.le X₀ Z₀
    _ = qualityCost Ψ Φ c ĉ 1 * Q ^ (1 / (σ + τ)) := by
      rw [qualityCost_eq_of_minimizer Ψ Φ c ĉ 1 X₀ Z₀ hunit]
      exact mul_comm _ _

/-- COST09: Zero quality is attained at zero expenditure. -/
theorem qualityCost_zero {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ : ℝ) (hσ : 0 < σ) (hΨ : HomogeneousInference Ψ σ)
    (c : Fin J → ℝ) (ĉ : Fin K → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hĉ : ∀ k, 0 ≤ ĉ k) :
    qualityCost Ψ Φ c ĉ 0 = 0 := by
  have hz : bundleCost c ĉ (zeroTokens J) (zeroTokens K) = 0 := by
    simp [bundleCost, tokenCost, zeroTokens]
  have hopt : IsQualityCostMinimizer Ψ Φ c ĉ 0 (zeroTokens J) (zeroTokens K) := by
    constructor
    · exact gain_zero_inference Ψ Φ (inference_zero_of_homogeneity Ψ σ hσ hΨ)
        (zeroTokens K)
    · intro Y W _
      rw [hz]
      exact add_nonneg (tokenCost_nonneg c hc Y) (tokenCost_nonneg ĉ hĉ W)
  exact (qualityCost_eq_of_minimizer Ψ Φ c ĉ 0 _ _ hopt).trans hz

end
end BBS2026

#print axioms BBS2026.tokenCost_nonneg
#print axioms BBS2026.tokenCost_scale
#print axioms BBS2026.bundleCost_scale
#print axioms BBS2026.gain_joint_scale
#print axioms BBS2026.scaleTokens_inv_cancel
#print axioms BBS2026.qualityCostMinimizer_scale
#print axioms BBS2026.qualityCost_eq_of_minimizer
#print axioms BBS2026.qualityCost_power_of_unitMinimizer
#print axioms BBS2026.qualityCost_zero
