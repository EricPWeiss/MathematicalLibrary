import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.ScreeningReplication

/-!
# BBS2026 — REP-PROP03/06: expected profit and optimal implementation

Source: arXiv:2502.07736v2, equations (11)–(13) and (24)–(27).
The standard regular screening argument: use the expected-payment
identity, subtract production costs, and integrate pointwise virtual
surplus inequalities. IR implies that the lowest-type rent cannot
be negative; the envelope transfer attains zero lowest-type rent.

The integrability of the competing and candidate objective integrands
is explicit in the comparison theorem. These are analytic proof
obligations, not new economic assumptions. The source-fidelity audit
must discharge them for the actual BBS schedules (including model
selection), and the irregular/ironed case of Proposition 3 is deferred.
-/

open MeasureTheory ProbabilityTheory Set MathEconLib

namespace BBS2026
namespace ScreeningReplication
noncomputable section

def virtualWeight (D : ValueDistribution) (θ : ℝ) : ℝ :=
  θ * D.realDensity θ - (1 - cdf (D : Measure ℝ) θ)

def weightedProfit (D : ValueDistribution) (Q C : ℝ → ℝ) (θ : ℝ) : ℝ :=
  Q θ * virtualWeight D θ - D.realDensity θ * C θ

def expectedProfit (D : ValueDistribution) (t C : ℝ → ℝ) : ℝ :=
  (∫ θ, t θ ∂(D : Measure ℝ)) - ∫ θ, C θ ∂(D : Measure ℝ)

def ProfitIntegrable (D : ValueDistribution) (Q C : ℝ → ℝ) : Prop :=
  IntervalIntegrable (fun θ => Q θ * virtualWeight D θ) volume 0 1 ∧
  IntervalIntegrable (fun θ => D.realDensity θ * C θ) volume 0 1

/-- Undo the normalization in MathEconLib's expected-payment theorem. -/
theorem expectedPayment_identity (D : ValueDistribution) (Q t : ℝ → ℝ)
    (hn : ∀ θ ∈ typeSet, 0 ≤ Q θ) (hic : IsIC Q t)
    (hs : D.IsSupportedOnInterval 0 1)
    (ha : (D : Measure ℝ) ≪ volume) :
    (∫ θ, t θ ∂(D : Measure ℝ)) =
      (∫ θ in (0 : ℝ)..1, Q θ * virtualWeight D θ) + t 0 := by
  obtain ⟨B, hB, hb⟩ := exists_quality_bound Q (ic_quality_monotone Q t hic) hn
  let P := normalizedProblem Q t B
  have hp := normalized_expectedPayment D Q t B hB hn hb hic
    D.realDensity hs ha (Filter.EventuallyEq.rfl)
  change D.expectedPayment P =
    (∫ θ in (0 : ℝ)..1, P.q θ * virtualWeight D θ) - P.U 0 at hp
  have hl : D.expectedPayment P = (∫ θ, t θ ∂(D : Measure ℝ)) / B := by
    change (∫ θ, t θ / B ∂(D : Measure ℝ)) = _
    simp only [div_eq_mul_inv, MeasureTheory.integral_mul_const]
  have hr : (∫ θ in (0 : ℝ)..1, P.q θ * virtualWeight D θ) =
      (∫ θ in (0 : ℝ)..1, Q θ * virtualWeight D θ) / B := by
    calc
      (∫ θ in (0 : ℝ)..1, P.q θ * virtualWeight D θ) =
          ∫ θ in (0 : ℝ)..1, (Q θ * virtualWeight D θ) / B := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hθ
        change (normalizedProblem Q t B).q θ * virtualWeight D θ = _
        rw [normalized_quality Q t B hB θ (hn θ hθ) (hb θ hθ)]
        ring
      _ = _ := by simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  have h0 : (0 : ℝ) ∈ typeSet := by norm_num [typeSet]
  have hu : P.U 0 = -t 0 / B := by
    change P.payoff 0 0 = _
    rw [normalized_payoff Q t B hB 0 0 (hn 0 h0) (hb 0 h0), zero_mul, zero_sub]
  rw [hl, hr, hu] at hp
  have he := congrArg (fun x : ℝ => x * B) hp
  field_simp [ne_of_gt hB] at he
  linarith

/-- The expected-profit identity behind (24), with lowest-type rent
retained instead of silently set to zero for competing mechanisms. -/
theorem expectedProfit_identity (D : ValueDistribution) (Q t C : ℝ → ℝ)
    (hn : ∀ θ ∈ typeSet, 0 ≤ Q θ) (hic : IsIC Q t)
    (hs : D.IsSupportedOnInterval 0 1)
    (ha : (D : Measure ℝ) ≪ volume) (hi : ProfitIntegrable D Q C) :
    expectedProfit D t C =
      (∫ θ in (0 : ℝ)..1, weightedProfit D Q C θ) + t 0 := by
  unfold expectedProfit
  rw [expectedPayment_identity D Q t hn hic hs ha,
    D.integral_eq_intervalIntegral_realDensity_mul C zero_le_one hs ha]
  unfold weightedProfit
  rw [intervalIntegral.integral_sub hi.1 hi.2]
  ring

theorem envelopeTransfer_zero (Q : ℝ → ℝ) : envelopeTransfer Q 0 = 0 := by
  simp [envelopeTransfer, envelopeRent]

/-- REP-PROP03/06: The standard sufficient optimality argument.
If the pointwise virtual allocation is monotone, its envelope
transfer is optimal among IC/IR alternatives with integrable objectives.
Production costs are schedule-dependent, so the same result applies
to a single technology or a selected technology. -/
theorem pointwiseVirtualProfit_optimalMenu
    (D : ValueDistribution) (Q C q c t : ℝ → ℝ)
    (hs : D.IsSupportedOnInterval 0 1)
    (ha : (D : Measure ℝ) ≪ volume)
    (hQ : ∀ θ ∈ typeSet, 0 ≤ Q θ)
    (hm : MonotoneOn Q typeSet)
    (hQint : ProfitIntegrable D Q C)
    (hq : ∀ θ ∈ typeSet, 0 ≤ q θ)
    (hic : IsIC q t) (hir : IsIR q t)
    (hqint : ProfitIntegrable D q c)
    (hpoint : ∀ θ ∈ typeSet, weightedProfit D q c θ ≤ weightedProfit D Q C θ) :
    IsIC Q (envelopeTransfer Q) ∧ IsIR Q (envelopeTransfer Q) ∧
      expectedProfit D t c ≤ expectedProfit D (envelopeTransfer Q) C := by
  obtain ⟨hic', hir'⟩ := envelope_implements Q hm hQ
  refine ⟨hic', hir', ?_⟩
  rw [expectedProfit_identity D q t c hq hic hs ha hqint,
    expectedProfit_identity D Q (envelopeTransfer Q) C hQ hic' hs ha hQint,
    envelopeTransfer_zero]
  have h0 : (0 : ℝ) ∈ typeSet := by norm_num [typeSet]
  have hr := hir 0 h0
  rw [zero_mul, zero_sub] at hr
  have hi : (∫ θ in (0 : ℝ)..1, weightedProfit D q c θ) ≤
      ∫ θ in (0 : ℝ)..1, weightedProfit D Q C θ :=
    intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      (hqint.1.sub hqint.2) (hQint.1.sub hQint.2) hpoint
  linarith only [hi, hr]

end
end ScreeningReplication

namespace Proposition6Replication
noncomputable section
open Proposition5Replication ScreeningReplication

/-- The allocation already proved in VirtualAllocationLemmas has
the transfers in (27) and is IC/IR. The schedule may switch models. -/
theorem exists_virtualMenu_ICIR {L : ℕ} (hL : 0 < L)
    (φ : ℝ → ℝ) (hφ : Monotone φ) (σ : ℝ) (δ κ : Fin L → ℝ)
    (hσ : 0 < σ) (hδ : ∀ l, σ ≤ δ l)
    (hδ1 : ∀ l, δ l < 1) (hκ : ∀ l, 0 < κ l) :
    ∃ q : ℝ → Fin L → ℝ,
      (∀ θ, IsPublishedAllocation (φ θ) δ κ (q θ)) ∧
      (∀ θ, IsVirtualOptimal (φ θ) σ δ κ (q θ)) ∧
      IsIC (fun θ => aggregateModelQuality σ (q θ))
        (envelopeTransfer (fun θ => aggregateModelQuality σ (q θ))) ∧
      IsIR (fun θ => aggregateModelQuality σ (q θ))
        (envelopeTransfer (fun θ => aggregateModelQuality σ (q θ))) := by
  obtain ⟨q, hp, ho, hm⟩ := exists_monotoneVirtualSchedule hL φ hφ σ δ κ hσ hδ hδ1 hκ
  have hn : ∀ θ ∈ typeSet, 0 ≤ aggregateModelQuality σ (q θ) :=
    fun θ _ => aggregateModelQuality_nonneg σ (q θ) (ho θ).1
  obtain ⟨hic, hir⟩ := envelope_implements _ (hm.monotoneOn typeSet) hn
  exact ⟨q, hp, ho, hic, hir⟩

/-- Equation (24): under the density/virtual-type identity, the
pointwise optimum of Proposition 6 dominates every alternative.
This lemma isolates the density algebra from the integral proof. -/
theorem virtualMenu_weightedDominance {L : ℕ}
    (D : ValueDistribution) (φ : ℝ → ℝ) (σ : ℝ) (δ κ : Fin L → ℝ)
    (q y : ℝ → Fin L → ℝ)
    (hφ : ∀ θ ∈ typeSet, virtualWeight D θ = D.realDensity θ * φ θ)
    (ho : ∀ θ ∈ typeSet, IsVirtualOptimal (φ θ) σ δ κ (q θ))
    (hy : ∀ θ ∈ typeSet, ∀ l, 0 ≤ y θ l) :
    ∀ θ ∈ typeSet,
      weightedProfit D (fun r => aggregateModelQuality σ (y r))
        (fun r => totalModelCost δ κ (y r)) θ ≤
      weightedProfit D (fun r => aggregateModelQuality σ (q r))
        (fun r => totalModelCost δ κ (q r)) θ := by
  intro θ hθ
  have h := (ho θ hθ).2 (y θ) (hy θ hθ)
  have hh := mul_le_mul_of_nonneg_left h (D.realDensity_nonneg θ)
  unfold totalModelSurplus at hh
  unfold weightedProfit
  rw [hφ θ hθ]
  nlinarith only [hh]

end
end Proposition6Replication
end BBS2026

#print axioms BBS2026.ScreeningReplication.expectedPayment_identity
#print axioms BBS2026.ScreeningReplication.expectedProfit_identity
#print axioms BBS2026.ScreeningReplication.envelopeTransfer_zero
#print axioms BBS2026.ScreeningReplication.pointwiseVirtualProfit_optimalMenu
#print axioms BBS2026.Proposition6Replication.exists_virtualMenu_ICIR
#print axioms BBS2026.Proposition6Replication.virtualMenu_weightedDominance
