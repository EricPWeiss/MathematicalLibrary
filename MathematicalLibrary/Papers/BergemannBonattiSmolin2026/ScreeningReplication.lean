import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.VirtualAllocationLemmas
import MathEconLib.SingleParameter.Payment
import MathEconLib.ValueDistribution.ExpectedPayment

/-!
# BBS2026 — REP-PROP03/06: scalar screening and payment identity

Source: arXiv:2502.07736v2, Section 4.1 (11)–(13), Section 5.2
(24)–(27), Appendix A proof of Propositions 3 and 6.
The paper invokes the standard single-parameter screening argument.
Reuse the pinned MathEconLib envelope and expected-payment results.
Its allocation is in [0,1], unlike BBS quality; normalize by a
positive bound B. IC implies monotonicity, hence a bound on [0,1].
The normalization is not an economic restriction.

This module treats regular virtual values, not the Myerson ironing
step for irregular distributions in Proposition 3.
-/

open MeasureTheory ProbabilityTheory Set MathEconLib
open scoped BigOperators

namespace BBS2026
namespace ScreeningReplication
noncomputable section

def typeSet : Set ℝ := Icc 0 1

def IsIC (Q t : ℝ → ℝ) : Prop :=
  ∀ θ ∈ typeSet, ∀ r ∈ typeSet, θ * Q r - t r ≤ θ * Q θ - t θ

def IsIR (Q t : ℝ → ℝ) : Prop :=
  ∀ θ ∈ typeSet, 0 ≤ θ * Q θ - t θ

def envelopeRent (Q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..θ, Q r

def envelopeTransfer (Q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  θ * Q θ - envelopeRent Q θ

theorem ic_quality_monotone (Q t : ℝ → ℝ) (hic : IsIC Q t) :
    MonotoneOn Q typeSet := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with h | h
  · rw [h]
  · have h1 := hic x hx y hy
    have h2 := hic y hy x hx
    by_contra hn
    have hp := mul_pos (sub_pos.mpr h) (sub_pos.mpr (lt_of_not_ge hn))
    nlinarith only [h1, h2, hp]

theorem exists_quality_bound (Q : ℝ → ℝ) (hm : MonotoneOn Q typeSet)
    (hn : ∀ θ ∈ typeSet, 0 ≤ Q θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ θ ∈ typeSet, Q θ ≤ B := by
  refine ⟨max 1 (Q 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro θ hθ
  exact (hm hθ (by norm_num [typeSet] : (1 : ℝ) ∈ typeSet) hθ.2).trans
    (le_max_right _ _)

/-- Normalize utility by B, extending allocation outside the type
interval by clipping only to satisfy MathEconLib's global range field. -/
def normalizedProblem (Q t : ℝ → ℝ) (B : ℝ) : SingleParameterProblem ℝ where
  lowestType := 0
  highestType := 1
  allocation := fun θ => max 0 (min 1 (Q θ / B))
  allocation_range := by
    intro θ
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  payment := fun θ => t θ / B
  strategy := id

theorem normalized_quality (Q t : ℝ → ℝ) (B : ℝ)
    (hB : 0 < B) (θ : ℝ) (hn : 0 ≤ Q θ) (hb : Q θ ≤ B) :
    (normalizedProblem Q t B).q θ = Q θ / B := by
  change max 0 (min 1 (Q θ / B)) = Q θ / B
  rw [min_eq_right ((div_le_iff₀ hB).2 (by simpa using hb)),
    max_eq_right (div_nonneg hn hB.le)]

theorem normalized_payoff (Q t : ℝ → ℝ) (B : ℝ) (hB : 0 < B)
    (θ r : ℝ) (hn : 0 ≤ Q r) (hb : Q r ≤ B) :
    (normalizedProblem Q t B).payoff θ r = (θ * Q r - t r) / B := by
  change θ * (normalizedProblem Q t B).q r - t r / B = _
  rw [normalized_quality Q t B hB r hn hb]
  ring

theorem normalized_ic (Q t : ℝ → ℝ) (B : ℝ) (hB : 0 < B)
    (hn : ∀ θ ∈ typeSet, 0 ≤ Q θ) (hb : ∀ θ ∈ typeSet, Q θ ≤ B)
    (hic : IsIC Q t) :
    SingleParameterProblem.HasTypeDeviationIC (normalizedProblem Q t B) := by
  constructor
  intro θ hθ r hr
  change θ ∈ typeSet at hθ
  change r ∈ typeSet at hr
  change (normalizedProblem Q t B).payoff θ r ≤
    (normalizedProblem Q t B).payoff θ θ
  rw [normalized_payoff Q t B hB θ r (hn r hr) (hb r hr),
    normalized_payoff Q t B hB θ θ (hn θ hθ) (hb θ hθ)]
  exact div_le_div_of_nonneg_right (hic θ hθ r hr) hB.le

/-- REP-PROP03/06: necessity of the envelope identity, without requiring
a continuous quality schedule (switching and bunching are permitted). -/
theorem ic_envelope (Q t : ℝ → ℝ) (hn : ∀ θ ∈ typeSet, 0 ≤ Q θ)
    (hic : IsIC Q t) (θ : ℝ) (hθ : θ ∈ typeSet) :
    θ * Q θ - t θ = -t 0 + envelopeRent Q θ := by
  obtain ⟨B, hB, hb⟩ := exists_quality_bound Q (ic_quality_monotone Q t hic) hn
  let P := normalizedProblem Q t B
  letI : SingleParameterProblem.HasTypeDeviationIC P := normalized_ic Q t B hB hn hb hic
  have h := P.integral_rep θ hθ
  have h0 : (0 : ℝ) ∈ typeSet := by norm_num [typeSet]
  have hU (r : ℝ) (hr : r ∈ typeSet) : P.U r = (r * Q r - t r) / B :=
    normalized_payoff Q t B hB r r (hn r hr) (hb r hr)
  change P.U θ = P.U 0 + (∫ r in (0 : ℝ)..θ, P.q r) at h
  rw [hU θ hθ, hU 0 h0] at h
  have hint : (∫ r in (0 : ℝ)..θ, P.q r) = (∫ r in (0 : ℝ)..θ, Q r) / B := by
    calc
      (∫ r in (0 : ℝ)..θ, P.q r) =
          ∫ r in (0 : ℝ)..θ, Q r / B := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [Set.uIcc_of_le hθ.1] at hr
        exact normalized_quality Q t B hB r (hn r ⟨hr.1, hr.2.trans hθ.2⟩)
          (hb r ⟨hr.1, hr.2.trans hθ.2⟩)
      _ = _ := by
        simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const]
  rw [hint, zero_mul, zero_sub] at h
  unfold envelopeRent
  have he := congrArg (fun x : ℝ => x * B) h
  field_simp [ne_of_gt hB] at he
  linarith

/-- Elementary integral bounds implement the paper's transfer formula. -/
theorem envelope_implements (Q : ℝ → ℝ) (hm : MonotoneOn Q typeSet)
    (hn : ∀ θ ∈ typeSet, 0 ≤ Q θ) :
    IsIC Q (envelopeTransfer Q) ∧ IsIR Q (envelopeTransfer Q) := by
  have hi (a b : ℝ) (ha : a ∈ typeSet) (hb : b ∈ typeSet) (hab : a ≤ b) :
      IntervalIntegrable Q volume a b := by
    apply MonotoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hm.mono (fun x hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩)
  have h0 : (0 : ℝ) ∈ typeSet := by norm_num [typeSet]
  have hbnd (a b : ℝ) (ha : a ∈ typeSet) (hb : b ∈ typeSet) (hab : a ≤ b) :
      (b - a) * Q a ≤ envelopeRent Q b - envelopeRent Q a ∧
      envelopeRent Q b - envelopeRent Q a ≤ (b - a) * Q b := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 a h0 ha ha.1) (hi a b ha hb hab)
    have hlow := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (c := Q a)) (hi a b ha hb hab)
      (fun r hr => hm ha ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩ hr.1)
    have hupp := intervalIntegral.integral_mono_on hab
      (hi a b ha hb hab) (intervalIntegrable_const (c := Q b))
      (fun r hr => hm ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩ hb hr.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow hupp
    unfold envelopeRent
    constructor <;> linarith
  constructor
  · intro θ hθ r hr
    unfold envelopeTransfer
    rcases le_total r θ with h | h
    · have h' := (hbnd r θ hr hθ h).1
      linarith
    · have h' := (hbnd θ r hθ hr h).2
      linarith
  · intro θ hθ
    have h := intervalIntegral.integral_nonneg (μ := volume) hθ.1
      (fun r hr => hn r ⟨hr.1, hr.2.trans hθ.2⟩)
    unfold envelopeTransfer envelopeRent
    linarith

/-- REP-PROP03/06: the standard virtual-payment identity. The density
is the distribution's RN density a.e.; no regularity or ironing is
assumed for this identity itself. -/
theorem normalized_expectedPayment (D : ValueDistribution) (Q t : ℝ → ℝ)
    (B : ℝ) (hB : 0 < B) (hn : ∀ θ ∈ typeSet, 0 ≤ Q θ)
    (hb : ∀ θ ∈ typeSet, Q θ ≤ B) (hic : IsIC Q t)
    (f : ℝ → ℝ) (hs : D.IsSupportedOnInterval 0 1)
    (ha : (D : Measure ℝ) ≪ volume)
    (hf : f =ᵐ[volume.restrict typeSet] D.realDensity) :
    D.expectedPayment (normalizedProblem Q t B) =
      (∫ θ in (0 : ℝ)..1, (normalizedProblem Q t B).q θ *
        (θ * f θ - (1 - cdf (D : Measure ℝ) θ))) -
      (normalizedProblem Q t B).U 0 := by
  let P := normalizedProblem Q t B
  letI : SingleParameterProblem.HasTypeDeviationIC P := normalized_ic Q t B hB hn hb hic
  exact D.expectedPayment_eq_integral_q_mul_sub_one_sub_cdf P f zero_le_one hs ha hf

end
end ScreeningReplication
end BBS2026

#print axioms BBS2026.ScreeningReplication.ic_quality_monotone
#print axioms BBS2026.ScreeningReplication.exists_quality_bound
#print axioms BBS2026.ScreeningReplication.normalized_quality
#print axioms BBS2026.ScreeningReplication.normalized_payoff
#print axioms BBS2026.ScreeningReplication.normalized_ic
#print axioms BBS2026.ScreeningReplication.ic_envelope
#print axioms BBS2026.ScreeningReplication.envelope_implements
#print axioms BBS2026.ScreeningReplication.normalized_expectedPayment
