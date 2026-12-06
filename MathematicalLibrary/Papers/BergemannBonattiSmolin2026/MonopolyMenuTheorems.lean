import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.MonopolyProfitLemmas
import Mathlib.Analysis.Convex.Deriv

/-!
# BBS2026 — REP-PROP03/06: regular optimal menu assembly

Source: arXiv:2502.07736v2, equations (11)–(13), (24)–(27).
For Proposition 3, the paper invokes the standard Mussa–Rosen
argument using the general cost function in Lemma 1. Its FOC is
sufficient by convexity. For Proposition 6, pointwise optimality
was already proved in VirtualAllocationLemmas.

These theorems are regular-case comparisons. They require the
candidate's monotonicity and integrability of both objective
integrands; the corresponding existence and integrability proofs
for all published schedules are not claimed here. Proposition 3's
general cost properties (Lemma 1) and Myerson ironing remain
separate. No assumption of fine-tuning homogeneity is imposed on
the Proposition 3 cost function.
-/

open MeasureTheory Set MathEconLib

namespace BBS2026
namespace ScreeningReplication
noncomputable section

/-- The FOC (12) maximizes virtual surplus for the general convex cost. -/
theorem convexCost_foc_maximizes (C : ℝ → ℝ) (v q y : ℝ)
    (hc : ConvexOn ℝ (Ici 0) C) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (hd : HasDerivWithinAt C v (Ici 0) q) :
    v * y - C y ≤ v * q - C q := by
  rcases lt_trichotomy q y with hlt | heq | hgt
  · have h := hc.le_slope_of_hasDerivWithinAt hq hy hlt hd
    rw [slope_def_field] at h
    have hh := (le_div_iff₀ (sub_pos.mpr hlt)).1 h
    linarith
  · rw [heq]
  · have h := hc.slope_le_of_hasDerivWithinAt hy hq hgt hd
    rw [slope_def_field] at h
    have hh := (div_le_iff₀ (sub_pos.mpr hgt)).1 h
    linarith

/-- Regular-case pointwise version of Proposition 3, including exclusion. -/
theorem singleModel_virtualMaximizes (C : ℝ → ℝ) (v q y : ℝ)
    (hc : ConvexOn ℝ (Ici 0) C) (hC0 : C 0 = 0)
    (hCn : ∀ x, 0 ≤ x → 0 ≤ C x) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (hsol : (v ≤ 0 ∧ q = 0) ∨
      (0 < v ∧ HasDerivWithinAt C v (Ici 0) q)) :
    v * y - C y ≤ v * q - C q := by
  rcases hsol with ⟨hv, rfl⟩ | ⟨_, hd⟩
  · rw [hC0, mul_zero, sub_zero]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hv hy).trans (hCn y hy))
  · exact convexCost_foc_maximizes C v q y hc hq hy hd

/-- REP-PROP03: regular screening optimality given the cost properties,
FOC/exclusion schedule, monotonicity, and the integrability obligations.
This is not the irregular/ironed case of the published theorem. -/
theorem proposition3_regular_comparison (D : ValueDistribution)
    (C φ Q q t : ℝ → ℝ)
    (hs : D.IsSupportedOnInterval 0 1) (ha : (D : Measure ℝ) ≪ volume)
    (hφ : ∀ θ ∈ typeSet, virtualWeight D θ = D.realDensity θ * φ θ)
    (hc : ConvexOn ℝ (Ici 0) C) (hC0 : C 0 = 0)
    (hCn : ∀ x, 0 ≤ x → 0 ≤ C x)
    (hQ : ∀ θ ∈ typeSet, 0 ≤ Q θ) (hm : MonotoneOn Q typeSet)
    (hsol : ∀ θ ∈ typeSet, (φ θ ≤ 0 ∧ Q θ = 0) ∨
      (0 < φ θ ∧ HasDerivWithinAt C (φ θ) (Ici 0) (Q θ)))
    (hQint : ProfitIntegrable D Q (C ∘ Q))
    (hq : ∀ θ ∈ typeSet, 0 ≤ q θ) (hic : IsIC q t) (hir : IsIR q t)
    (hqint : ProfitIntegrable D q (C ∘ q)) :
    IsIC Q (envelopeTransfer Q) ∧ IsIR Q (envelopeTransfer Q) ∧
      expectedProfit D t (C ∘ q) ≤ expectedProfit D (envelopeTransfer Q) (C ∘ Q) := by
  apply pointwiseVirtualProfit_optimalMenu D Q (C ∘ Q) q (C ∘ q) t
    hs ha hQ hm hQint hq hic hir hqint
  intro θ hθ
  have hh := singleModel_virtualMaximizes C (φ θ) (Q θ) (q θ)
    hc hC0 hCn (hQ θ hθ) (hq θ hθ) (hsol θ hθ)
  have h := mul_le_mul_of_nonneg_left hh (D.realDensity_nonneg θ)
  unfold weightedProfit
  rw [hφ θ hθ]
  simp only [Function.comp_apply]
  nlinarith only [h]

end
end ScreeningReplication

namespace Proposition6Replication
noncomputable section
open ScreeningReplication Proposition5Replication

/-- REP-PROP06: the pointwise optimal monotone allocation and transfer
dominate each feasible IC/IR rival in expected profit, subject to the
explicit analytic integrability and density-representation obligations. -/
theorem proposition6_regular_comparison {L : ℕ} (D : ValueDistribution)
    (φ : ℝ → ℝ) (σ : ℝ) (δ κ : Fin L → ℝ)
    (q y : ℝ → Fin L → ℝ) (t : ℝ → ℝ)
    (hs : D.IsSupportedOnInterval 0 1) (ha : (D : Measure ℝ) ≪ volume)
    (hφ : ∀ θ ∈ typeSet, virtualWeight D θ = D.realDensity θ * φ θ)
    (ho : ∀ θ ∈ typeSet, IsVirtualOptimal (φ θ) σ δ κ (q θ))
    (hm : MonotoneOn (fun θ => aggregateModelQuality σ (q θ)) typeSet)
    (hy : ∀ θ ∈ typeSet, ∀ l, 0 ≤ y θ l)
    (hic : IsIC (fun θ => aggregateModelQuality σ (y θ)) t)
    (hir : IsIR (fun θ => aggregateModelQuality σ (y θ)) t)
    (hqint : ProfitIntegrable D (fun θ => aggregateModelQuality σ (q θ))
      (fun θ => totalModelCost δ κ (q θ)))
    (hyint : ProfitIntegrable D (fun θ => aggregateModelQuality σ (y θ))
      (fun θ => totalModelCost δ κ (y θ))) :
    IsIC (fun θ => aggregateModelQuality σ (q θ))
      (envelopeTransfer (fun θ => aggregateModelQuality σ (q θ))) ∧
    IsIR (fun θ => aggregateModelQuality σ (q θ))
      (envelopeTransfer (fun θ => aggregateModelQuality σ (q θ))) ∧
    expectedProfit D t (fun θ => totalModelCost δ κ (y θ)) ≤
      expectedProfit D (envelopeTransfer (fun θ => aggregateModelQuality σ (q θ)))
        (fun θ => totalModelCost δ κ (q θ)) := by
  apply pointwiseVirtualProfit_optimalMenu D
    (fun θ => aggregateModelQuality σ (q θ)) (fun θ => totalModelCost δ κ (q θ))
    (fun θ => aggregateModelQuality σ (y θ)) (fun θ => totalModelCost δ κ (y θ))
    t hs ha (fun θ hθ => aggregateModelQuality_nonneg σ (q θ) (ho θ hθ).1)
    hm hqint (fun θ hθ => aggregateModelQuality_nonneg σ (y θ) (hy θ hθ))
    hic hir hyint
  exact virtualMenu_weightedDominance D φ σ δ κ q y hφ ho hy

end
end Proposition6Replication
end BBS2026

#print axioms BBS2026.ScreeningReplication.convexCost_foc_maximizes
#print axioms BBS2026.ScreeningReplication.singleModel_virtualMaximizes
#print axioms BBS2026.ScreeningReplication.proposition3_regular_comparison
#print axioms BBS2026.Proposition6Replication.proposition6_regular_comparison
