import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.ModelCostTheorem
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Lemmas
import Mathlib.Analysis.Convex.Function

/-!
# BBS2026 — REP-LEM01: general (not jointly homogeneous) cost shape

Source: arXiv:2502.07736v2, Section 4.1 (10), Appendix A proof
of Lemma 1, p. 33, and footnote 3.
Reuse the original exact-output cost definition from Lemma 3;
the definitions do not require fine-tuning homogeneity.

The paper's strict concavity statement is qualified by positive
gain. We use strict concavity on positive-output bundles only,
not the inconsistent global assumption. The strict convexity
proof below is on positive target qualities. The zero endpoint,
general attainment (boundary closedness), differentiability of C
and right-derivative conclusion remain source-audit obligations.
-/

open Set Filter
open scoped BigOperators Topology

namespace BBS2026
namespace Lemma1Replication
noncomputable section

open Lemma3Replication

theorem modelExpenditure_nonneg {J K : ℕ} (c : Fin J → ℝ) (cf : Fin K → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hf : ∀ k, 0 ≤ cf k)
    (x : TokenVector J) (z : TokenVector K) :
    0 ≤ modelExpenditure c cf x z :=
  add_nonneg (expenditure_nonneg c hc x) (expenditure_nonneg cf hf z)

theorem modelCostSet_bddBelow {J K : ℕ} (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K) (c : Fin J → ℝ) (cf : Fin K → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hf : ∀ k, 0 ≤ cf k) (Q : ℝ) :
    BddBelow (modelCostSet Ψ Φ c cf Q) := by
  refine ⟨0, ?_⟩
  intro v hv
  obtain ⟨x, z, _, rfl⟩ := hv
  exact modelExpenditure_nonneg c cf hc hf x z

theorem modelCost_eq_minimizer {J K : ℕ} (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K) (c : Fin J → ℝ) (cf : Fin K → ℝ)
    (Q : ℝ) (x : TokenVector J) (z : TokenVector K)
    (hm : IsModelCostMinimizer Ψ Φ c cf Q x z) :
    modelCost Ψ Φ c cf Q = modelExpenditure c cf x z := by
  have hl : IsLeast (modelCostSet Ψ Φ c cf Q) (modelExpenditure c cf x z) := by
    refine ⟨⟨x, z, hm.1, rfl⟩, ?_⟩
    intro v hv
    obtain ⟨y, w, hq, rfl⟩ := hv
    exact hm.2 y w hq
  exact hl.csInf_eq

theorem generalCost_zero {J K : ℕ} (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K) (σ : ℝ) (hσ : 0 < σ)
    (hhom : HomogeneousInference Ψ σ)
    (c : Fin J → ℝ) (cf : Fin K → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hf : ∀ k, 0 ≤ cf k) :
    modelCost Ψ Φ c cf 0 = 0 := by
  have hm : IsModelCostMinimizer Ψ Φ c cf 0 (zeroTokens J) (zeroTokens K) := by
    constructor
    · exact gain_zero_inference Ψ Φ (inference_zero_of_homogeneity Ψ σ hσ hhom) _
    · intro x z _
      unfold modelExpenditure
      rw [expenditure_zeroTokens, expenditure_zeroTokens, zero_add]
      exact add_nonneg (expenditure_nonneg c hc x) (expenditure_nonneg cf hf z)
  rw [modelCost_eq_minimizer Ψ Φ c cf 0 _ _ hm]
  simp only [modelExpenditure, expenditure_zeroTokens, zero_add]

/-- Reducing positive output by scaling only inference reduces cost.
No homogeneity of fine tuning is used. -/
theorem cheaper_bundle_at_lower_quality {J K : ℕ} (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K) (σ : ℝ) (hσ : 0 < σ)
    (hhom : HomogeneousInference Ψ σ) (hΦ : NonnegativeTechnology Φ)
    (c : Fin J → ℝ) (cf : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (x : TokenVector J) (z : TokenVector K)
    (Q : ℝ) (hQ : 0 < Q) (hlt : Q < gain Ψ Φ x z) :
    ∃ y : TokenVector J, gain Ψ Φ y z = Q ∧
      modelExpenditure c cf y z < modelExpenditure c cf x z := by
  let G := gain Ψ Φ x z
  have hG : 0 < G := hQ.trans hlt
  let r := (Q / G) ^ (1 / σ)
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hQ hG) _
  have hr1 : r < 1 := by
    change (Q / G) ^ (1 / σ) < 1
    calc
      (Q / G) ^ (1 / σ) < (1 : ℝ) ^ (1 / σ) :=
        Real.rpow_lt_rpow (div_nonneg hQ.le hG.le)
          (show Q / G < (1 : ℝ) from (div_lt_iff₀ hG).2 (by simpa [G] using hlt))
          (one_div_pos.mpr hσ)
      _ = 1 := Real.one_rpow _
  refine ⟨scaleTokens r hr.le x, ?_, ?_⟩
  · rw [gain_homogeneous_inference Ψ Φ σ hhom r hr x z]
    have hrpow : r ^ σ = Q / G := by
      unfold r
      rw [← Real.rpow_mul (div_nonneg hQ.le hG.le),
        div_mul_cancel₀ 1 (ne_of_gt hσ), Real.rpow_one]
    change r ^ σ * G = Q
    rw [hrpow]
    exact div_mul_cancel₀ Q (ne_of_gt hG)
  · have hx : 0 < Ψ x := by
      by_contra hn
      have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) (hΦ z)
      exact (not_lt_of_ge hh) hG
    have hex := expenditure_pos_of_output_pos Ψ σ hσ hhom c hc x hx
    unfold modelExpenditure
    rw [expenditure_scale]
    have hh := mul_lt_mul_of_pos_right hr1 hex
    linarith

theorem generalCost_strictMono_positive {J K : ℕ} (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K) (σ : ℝ) (hσ : 0 < σ)
    (hhom : HomogeneousInference Ψ σ) (hΦ : NonnegativeTechnology Φ)
    (c : Fin J → ℝ) (cf : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (hf : ∀ k, 0 < cf k)
    (hatt : ∀ Q : ℝ, 0 < Q → ∃ x z, IsModelCostMinimizer Ψ Φ c cf Q x z) :
    StrictMonoOn (modelCost Ψ Φ c cf) (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨x, z, hm⟩ := hatt b hb
  obtain ⟨y, hy, hcost⟩ := cheaper_bundle_at_lower_quality Ψ Φ σ hσ hhom hΦ
    c cf hc x z a ha (by rw [hm.1]; exact hab)
  have hle : modelCost Ψ Φ c cf a ≤ modelExpenditure c cf y z :=
    csInf_le (modelCostSet_bddBelow Ψ Φ c cf (fun j => (hc j).le)
      (fun k => (hf k).le) a) ⟨y, z, hy, rfl⟩
  rw [modelCost_eq_minimizer Ψ Φ c cf b x z hm]
  exact hle.trans_lt hcost

/-- Strict convexity of the exact-output cost at positive targets,
following the paper's strict-concavity argument. The output of
the mixed bundle exceeds the mixed target; scale inference down. -/
theorem generalCost_strictConvex_positive {J K : ℕ} (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K) (σ : ℝ) (hσ : 0 < σ)
    (hhom : HomogeneousInference Ψ σ) (hΦ : NonnegativeTechnology Φ)
    (c : Fin J → ℝ) (cf : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (hf : ∀ k, 0 < cf k)
    (hatt : ∀ Q : ℝ, 0 < Q → ∃ x z, IsModelCostMinimizer Ψ Φ c cf Q x z)
    (hstrict : JointStrictConcavityOn Ψ Φ (fun x z => 0 < gain Ψ Φ x z)) :
    StrictConvexOn ℝ (Ioi 0) (modelCost Ψ Φ c cf) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro Q₁ hQ₁ Q₂ hQ₂ hne a b ha hb hab
  obtain ⟨x₁, z₁, hm₁⟩ := hatt Q₁ hQ₁
  obtain ⟨x₂, z₂, hm₂⟩ := hatt Q₂ hQ₂
  have hdiff : x₁ ≠ x₂ ∨ z₁ ≠ z₂ := by
    by_contra! h
    exact hne (hm₁.1.symm.trans (by rw [h.1, h.2, hm₂.1]))
  let x := mixTokens a b ha.le hb.le x₁ x₂
  let z := mixTokens a b ha.le hb.le z₁ z₂
  have hmix : a * Q₁ + b * Q₂ < gain Ψ Φ x z := by
    have h := hstrict x₁ x₂ z₁ z₂
      (by change 0 < gain Ψ Φ x₁ z₁; rw [hm₁.1]; exact hQ₁)
      (by change 0 < gain Ψ Φ x₂ z₂; rw [hm₂.1]; exact hQ₂) hdiff a b ha hb hab
    rw [hm₁.1, hm₂.1] at h
    exact h
  have hQ : 0 < a * Q₁ + b * Q₂ := add_pos (mul_pos ha hQ₁) (mul_pos hb hQ₂)
  obtain ⟨y, hy, hlt⟩ := cheaper_bundle_at_lower_quality Ψ Φ σ hσ hhom hΦ c cf hc
    x z (a * Q₁ + b * Q₂) hQ hmix
  have hle : modelCost Ψ Φ c cf (a * Q₁ + b * Q₂) ≤ modelExpenditure c cf y z :=
    csInf_le (modelCostSet_bddBelow Ψ Φ c cf (fun j => (hc j).le)
      (fun k => (hf k).le) _) ⟨y, z, hy, rfl⟩
  change modelCost Ψ Φ c cf (a * Q₁ + b * Q₂) <
    a * modelCost Ψ Φ c cf Q₁ + b * modelCost Ψ Φ c cf Q₂
  rw [modelCost_eq_minimizer Ψ Φ c cf Q₁ x₁ z₁ hm₁,
    modelCost_eq_minimizer Ψ Φ c cf Q₂ x₂ z₂ hm₂]
  have hcost : modelExpenditure c cf x z =
    a * modelExpenditure c cf x₁ z₁ + b * modelExpenditure c cf x₂ z₂ := by
    unfold x z modelExpenditure
    rw [expenditure_mix, expenditure_mix]
    ring
  exact hle.trans_lt (hlt.trans_eq hcost)

/-- The ray inequality in the proof of Lemma 1 (p. 33).
The remaining limit argument must use InadaFineTuning and
justify the right derivative at the zero endpoint. -/
theorem ray_costRatio_le {J K : ℕ} (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K) (σ : ℝ) (hσ : 0 < σ)
    (hhom : HomogeneousInference Ψ σ)
    (c : Fin J → ℝ) (cf : Fin K → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hf : ∀ k, 0 ≤ cf k)
    (x : TokenVector J) (z : TokenVector K) (r : ℝ) (hr : 0 < r)
    (hx : 0 < Ψ x) (hz : 0 < Φ (scaleTokens r hr.le z)) :
    let Q := gain Ψ Φ (scaleTokens r hr.le x) (scaleTokens r hr.le z)
    modelCost Ψ Φ c cf Q / Q ≤
      (modelExpenditure c cf x z / Ψ x) /
        (Φ (scaleTokens r hr.le z) / r ^ (1 - σ)) := by
  dsimp only
  let Q := gain Ψ Φ (scaleTokens r hr.le x) (scaleTokens r hr.le z)
  have he : Q = r ^ σ * (Ψ x * Φ (scaleTokens r hr.le z)) :=
    gain_homogeneous_inference Ψ Φ σ hhom r hr x _
  have hQ : 0 < Q := by
    rw [he]
    exact mul_pos (Real.rpow_pos_of_pos hr _) (mul_pos hx hz)
  have hc' : modelCost Ψ Φ c cf Q ≤
      modelExpenditure c cf (scaleTokens r hr.le x) (scaleTokens r hr.le z) :=
    csInf_le (modelCostSet_bddBelow Ψ Φ c cf hc hf Q) ⟨_, _, rfl, rfl⟩
  have hscale : modelExpenditure c cf (scaleTokens r hr.le x)
      (scaleTokens r hr.le z) = r * modelExpenditure c cf x z := by
    unfold modelExpenditure
    rw [expenditure_scale, expenditure_scale]
    ring
  rw [hscale] at hc'
  change modelCost Ψ Φ c cf Q / Q ≤ _
  refine (div_le_div_of_nonneg_right hc' hQ.le).trans_eq ?_
  rw [he]
  have hp : r ^ σ * r ^ (1 - σ) = r := by
    rw [← Real.rpow_add hr, show σ + (1 - σ) = 1 by ring, Real.rpow_one]
  nth_rw 1 [← hp]
  field_simp [ne_of_gt hx, ne_of_gt hz, ne_of_gt (Real.rpow_pos_of_pos hr σ),
    ne_of_gt (Real.rpow_pos_of_pos hr (1 - σ))] <;> ring

end
end Lemma1Replication
end BBS2026

#print axioms BBS2026.Lemma1Replication.modelExpenditure_nonneg
#print axioms BBS2026.Lemma1Replication.modelCostSet_bddBelow
#print axioms BBS2026.Lemma1Replication.modelCost_eq_minimizer
#print axioms BBS2026.Lemma1Replication.generalCost_zero
#print axioms BBS2026.Lemma1Replication.cheaper_bundle_at_lower_quality
#print axioms BBS2026.Lemma1Replication.generalCost_strictMono_positive
#print axioms BBS2026.Lemma1Replication.generalCost_strictConvex_positive

#print axioms BBS2026.Lemma1Replication.ray_costRatio_le
