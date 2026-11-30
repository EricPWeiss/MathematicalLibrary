import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.FringeNecessaryEnvelope
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# BBS2026 — REP-PROP07: expected-profit identity and comparison

Source: arXiv:2502.07736v2, equations (31), (32), (45).
Use the necessary envelope and the existing MathEconLib tail-integral
theorem, so the virtual-profit objective is derived from transfers
and costs rather than taken as a new primitive. The lowest-type
utility is retained for arbitrary competitors.

Integrability of the density-weighted gross profit, tail and rent
terms is explicit in the final comparison. These analytic obligations
still need discharge for the chosen admissible mechanism class.
-/

open MeasureTheory Set MathEconLib ProbabilityTheory

namespace BBS2026
namespace Proposition7Replication
noncomputable section
open Lemma4Replication ScreeningReplication

def clampedType (θ : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one θ : ℝ)

def clampedFringeMarginal (σ δ cF : ℝ) (q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  typeMarginal (clampedType θ) σ δ cF (q (clampedType θ))

theorem clampedType_mem (θ : ℝ) : clampedType θ ∈ typeSet :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one θ).property

theorem clampedType_eq (θ : ℝ) (hθ : θ ∈ typeSet) :
    clampedType θ = θ := by
  unfold clampedType
  simp [Set.projIcc_of_mem zero_le_one hθ]

theorem clampedType_mono : Monotone clampedType := by
  intro x y hxy
  exact Set.monotone_projIcc zero_le_one hxy

theorem clampedFringeMarginal_eq (σ δ cF : ℝ) (q : ℝ → ℝ)
    (θ : ℝ) (hθ : θ ∈ typeSet) :
    clampedFringeMarginal σ δ cF q θ = typeMarginal θ σ δ cF (q θ) := by
  unfold clampedFringeMarginal
  rw [clampedType_eq θ hθ]

theorem clampedFringeMarginal_measurable (σ δ cF : ℝ) (q t : ℝ → ℝ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (hq : ∀ θ ∈ typeSet, 0 ≤ q θ) (hic : IsFringeIC σ δ cF q t) :
    Measurable (clampedFringeMarginal σ δ cF q) := by
  have hm := grossSchedule_monotone σ δ cF q t hσ hδ hcF hq hic
  have hg : Monotone (fun θ => grossSchedule σ δ cF q (clampedType θ)) :=
    fun x y hxy => hm (clampedType_mem x) (clampedType_mem y) (clampedType_mono hxy)
  have hf : Monotone (fun θ => fringeSlope (clampedType θ) σ cF) :=
    fun x y hxy => fringeSlope_mono _ _ σ cF (clampedType_mem x).1
      (clampedType_mono hxy) hσ hcF
  have he : clampedFringeMarginal σ δ cF q =
      fun θ => grossSchedule σ δ cF q (clampedType θ) -
        fringeSlope (clampedType θ) σ cF := by
    funext θ
    unfold clampedFringeMarginal grossSchedule
    rw [grossSlope_eq]
    ring
  rw [he]
  exact hg.measurable.sub hf.measurable

/-- Fubini/tail identity: expected information rent equals the
integral of marginal utility times the survival function. -/
theorem fringeRent_expected (D : ValueDistribution) (σ δ cF : ℝ)
    (q t : ℝ → ℝ) (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (hq : ∀ θ ∈ typeSet, 0 ≤ q θ) (hic : IsFringeIC σ δ cF q t)
    (hs : D.IsSupportedOnInterval 0 1) (ha : (D : Measure ℝ) ≪ volume) :
    (∫ θ, fringeRent σ δ cF q θ ∂(D : Measure ℝ)) =
      ∫ θ in (0 : ℝ)..1, typeMarginal θ σ δ cF (q θ) * (1 - cdf (D : Measure ℝ) θ) := by
  let g := clampedFringeMarginal σ δ cF q
  have h0 : (0 : ℝ) ∈ typeSet := by norm_num [typeSet]
  have h1 : (1 : ℝ) ∈ typeSet := by norm_num [typeSet]
  have hg : IntervalIntegrable g volume 0 1 := by
    apply (fringeMarginal_integrable_of_IC σ δ cF q t hσ hδ hcF hq hic
      0 1 h0 h1 zero_le_one).congr
    intro θ hθ
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hθ
    exact (clampedFringeMarginal_eq σ δ cF q θ ⟨hθ.1.le, hθ.2⟩).symm
  have he := D.integral_intervalIntegral_eq_integral_mul_probAtLeast
    (q := g) zero_le_one hs
    (clampedFringeMarginal_measurable σ δ cF q t hσ hδ hcF hq hic)
    hg (fun θ _ => typeMarginal_nonneg _ _ _ _ _)
  let : NullSingletonClass (D : Measure ℝ) := ⟨fun _ => ha (by simp)⟩
  calc
    (∫ θ, fringeRent σ δ cF q θ ∂(D : Measure ℝ)) =
        ∫ θ, (∫ r in (0 : ℝ)..θ, g r) ∂(D : Measure ℝ) := by
      apply integral_congr_ae
      filter_upwards [hs] with θ hθ
      unfold fringeRent
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hθ.1] at hr
      exact (clampedFringeMarginal_eq σ δ cF q r ⟨hr.1, hr.2.trans hθ.2⟩).symm
    _ = _ := he
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hθ
      change clampedFringeMarginal σ δ cF q θ * D.probAtLeast θ = _
      rw [clampedFringeMarginal_eq σ δ cF q θ hθ, D.probAtLeast_eq_one_sub_cdf]

def fringeExpectedProfit (D : ValueDistribution) (cL : ℝ) (q t : ℝ → ℝ) : ℝ :=
  ∫ θ, (t θ - cL * q θ) ∂(D : Measure ℝ)

def weightedFringeProfit (D : ValueDistribution) (σ δ cF cL : ℝ)
    (q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  D.realDensity θ * (normalizedBuyerPayoff θ σ δ cF (q θ) - cL * q θ) -
    (1 - cdf (D : Measure ℝ) θ) * typeMarginal θ σ δ cF (q θ)

/-- Named analytic obligations for a candidate or rival mechanism. -/
structure FringeProfitIntegrable (D : ValueDistribution) (σ δ cF cL : ℝ)
    (q : ℝ → ℝ) : Prop where
  gross : IntervalIntegrable (fun θ => D.realDensity θ *
    (normalizedBuyerPayoff θ σ δ cF (q θ) - cL * q θ)) volume 0 1
  rent : IntervalIntegrable (fun θ => D.realDensity θ * fringeRent σ δ cF q θ) volume 0 1
  tail : IntervalIntegrable (fun θ => (1 - cdf (D : Measure ℝ) θ) *
    typeMarginal θ σ δ cF (q θ)) volume 0 1

theorem fringeProfit_identity (D : ValueDistribution) (σ δ cF cL : ℝ)
    (q t : ℝ → ℝ) (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (hq : ∀ θ ∈ typeSet, 0 ≤ q θ) (hic : IsFringeIC σ δ cF q t)
    (hs : D.IsSupportedOnInterval 0 1) (ha : (D : Measure ℝ) ≪ volume)
    (hi : FringeProfitIntegrable D σ δ cF cL q) :
    fringeExpectedProfit D cL q t =
      (∫ θ in (0 : ℝ)..1, weightedFringeProfit D σ δ cF cL q θ) -
        fringeUtility σ δ cF q t 0 := by
  let U0 := fringeUtility σ δ cF q t 0
  have hden : IntervalIntegrable D.realDensity volume 0 1 := by
    unfold ValueDistribution.realDensity
    exact intervalIntegrable_iff.mpr (Measure.integrable_toReal_rnDeriv (μ := (D : Measure ℝ)) (ν := volume)).integrableOn
  have hmass : (∫ θ in (0 : ℝ)..1, D.realDensity θ) = 1 := by
    have h := D.integral_eq_intervalIntegral_realDensity_mul (fun _ => (1 : ℝ))
      zero_le_one hs ha
    simpa using h.symm
  have htail := fringeRent_expected D σ δ cF q t hσ hδ hcF hq hic hs ha
  have hrent : (∫ θ in (0 : ℝ)..1, D.realDensity θ * fringeRent σ δ cF q θ) =
      ∫ θ in (0 : ℝ)..1, (1 - cdf (D : Measure ℝ) θ) * typeMarginal θ σ δ cF (q θ) := by
    rw [← D.integral_eq_intervalIntegral_realDensity_mul (fringeRent σ δ cF q)
      zero_le_one hs ha, htail]
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  unfold fringeExpectedProfit
  rw [D.integral_eq_intervalIntegral_realDensity_mul (fun θ => t θ - cL * q θ)
    zero_le_one hs ha]
  have he : (∫ θ in (0 : ℝ)..1, D.realDensity θ * (t θ - cL * q θ)) =
      ∫ θ in (0 : ℝ)..1,
        (D.realDensity θ * (normalizedBuyerPayoff θ σ δ cF (q θ) - cL * q θ) -
          D.realDensity θ * fringeRent σ δ cF q θ) - D.realDensity θ * U0 := by
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hθ
    have hu := fringeIC_envelope σ δ cF q t hσ hδ hcF hq hic θ hθ
    change normalizedBuyerPayoff θ σ δ cF (q θ) - t θ =
      U0 + fringeRent σ δ cF q θ at hu
    change D.realDensity θ * (t θ - cL * q θ) = _
    rw [show t θ = normalizedBuyerPayoff θ σ δ cF (q θ) -
      U0 - fringeRent σ δ cF q θ by linarith only [hu]]
    ring
  rw [he, intervalIntegral.integral_sub (hi.gross.sub hi.rent) (hden.mul_const U0),
    intervalIntegral.integral_sub hi.gross hi.rent, intervalIntegral.integral_mul_const,
    hmass, one_mul, hrent]
  unfold weightedFringeProfit
  rw [intervalIntegral.integral_sub hi.gross hi.tail]

theorem weightedFringeProfit_eq (D : ValueDistribution) (h : ℝ → ℝ)
    (σ δ cF cL : ℝ) (q : ℝ → ℝ) (θ : ℝ)
    (hθ : θ ∈ typeSet) (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (hq : 0 ≤ q θ)
    (hidentity : D.realDensity θ * h θ = 1 - cdf (D : Measure ℝ) θ) :
    weightedFringeProfit D σ δ cF cL q θ =
      D.realDensity θ * leaderVirtualProfit θ (h θ) σ δ cF cL (q θ) := by
  unfold weightedFringeProfit
  rw [virtualProfit_eq_payoff_marginal θ (h θ) σ δ cF cL (q θ)
    hθ.1 hσ hδ hcF hq, ← hidentity]
  ring

/-- Global profit comparison against arbitrary nonnegative IC/IR
rivals with integrable objectives, using the pointwise MHR optimum.
The candidate utility at type zero is zero by its envelope transfer. -/
theorem proposition7_profit_comparison (D : ValueDistribution)
    (h : ℝ → ℝ) (σ δ cF cL : ℝ) (y t : ℝ → ℝ)
    (hs : D.IsSupportedOnInterval 0 1) (ha : (D : Measure ℝ) ≪ volume)
    (hh : ∀ θ ∈ typeSet, 0 ≤ h θ) (hm : AntitoneOn h typeSet)
    (hidentity : ∀ θ ∈ typeSet,
      D.realDensity θ * h θ = 1 - cdf (D : Measure ℝ) θ)
    (hσ : ValidSigma σ) (hδ : ValidSigma δ) (hsδ : σ ≤ δ)
    (hcF : 0 < cF) (hcL : 0 < cL)
    (hy : ∀ θ ∈ typeSet, 0 ≤ y θ)
    (hic : IsFringeIC σ δ cF y t) (hir : IsFringeIR σ δ cF y t)
    (hyi : FringeProfitIntegrable D σ δ cF cL y)
    (hqi : FringeProfitIntegrable D σ δ cF cL
      (fun θ => pointwiseQuantity θ (h θ) σ δ cF cL)) :
    let q := fun θ => pointwiseQuantity θ (h θ) σ δ cF cL
    IsFringeIC σ δ cF q (fringeTransfer σ δ cF q) ∧
    IsFringeIR σ δ cF q (fringeTransfer σ δ cF q) ∧
      fringeExpectedProfit D cL y t ≤
      fringeExpectedProfit D cL q (fringeTransfer σ δ cF q) := by
  dsimp only
  let q := fun θ => pointwiseQuantity θ (h θ) σ δ cF cL
  obtain ⟨hicq, hirq, _, hopt⟩ :=
    pointwiseFringeMenu_ICIR h σ δ cF cL hh hm hσ hδ hsδ hcF hcL
  have hq : ∀ θ ∈ typeSet, 0 ≤ q θ := fun θ ht =>
    (pointwiseQuantity_optimal θ (h θ) σ δ cF cL ht.1 hσ hδ hsδ hcF hcL).1
  refine ⟨hicq, hirq, ?_⟩
  change fringeExpectedProfit D cL y t ≤ fringeExpectedProfit D cL q (fringeTransfer σ δ cF q)
  rw [fringeProfit_identity D σ δ cF cL y t hσ hδ.1 hcF hy hic hs ha hyi,
    fringeProfit_identity D σ δ cF cL q (fringeTransfer σ δ cF q)
      hσ hδ.1 hcF hq hicq hs ha hqi]
  have hz : fringeUtility σ δ cF q (fringeTransfer σ δ cF q) 0 = 0 := by
    simp [fringeUtility, fringeTransfer, fringeRent]
  rw [hz, sub_zero]
  have h0 : (0 : ℝ) ∈ typeSet := by norm_num [typeSet]
  have hu : 0 ≤ fringeUtility σ δ cF y t 0 := hir 0 h0
  have hp : ∀ θ ∈ typeSet, weightedFringeProfit D σ δ cF cL y θ ≤
      weightedFringeProfit D σ δ cF cL q θ := by
    intro θ ht
    rw [weightedFringeProfit_eq D h σ δ cF cL y θ ht hσ hδ.1 hcF (hy θ ht) (hidentity θ ht),
      weightedFringeProfit_eq D h σ δ cF cL q θ ht hσ hδ.1 hcF (hq θ ht) (hidentity θ ht)]
    exact mul_le_mul_of_nonneg_left (hopt θ ht (y θ) (hy θ ht)) (D.realDensity_nonneg θ)
  have hi : (∫ θ in (0 : ℝ)..1, weightedFringeProfit D σ δ cF cL y θ) ≤
      ∫ θ in (0 : ℝ)..1, weightedFringeProfit D σ δ cF cL q θ :=
    intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      (hyi.gross.sub hyi.tail) (hqi.gross.sub hqi.tail) hp
  linarith only [hu, hi]

end
end Proposition7Replication
end BBS2026

#print axioms BBS2026.Proposition7Replication.clampedType_mem
#print axioms BBS2026.Proposition7Replication.clampedType_eq
#print axioms BBS2026.Proposition7Replication.clampedType_mono
#print axioms BBS2026.Proposition7Replication.clampedFringeMarginal_eq
#print axioms BBS2026.Proposition7Replication.clampedFringeMarginal_measurable
#print axioms BBS2026.Proposition7Replication.fringeRent_expected
#print axioms BBS2026.Proposition7Replication.fringeProfit_identity
#print axioms BBS2026.Proposition7Replication.weightedFringeProfit_eq
#print axioms BBS2026.Proposition7Replication.proposition7_profit_comparison
