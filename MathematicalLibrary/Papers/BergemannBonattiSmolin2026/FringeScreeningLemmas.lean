import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.FringeThresholdLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.ScreeningReplication
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# BBS2026 — REP-PROP07: nonseparable screening implementation

Source: arXiv:2502.07736v2, equations (31)–(32), Section 6,
and the final implementability step in the Appendix A proof.

For fixed leader quantity q, the marginal utility of type θ
is max(0, q^δ - fringeTarget(θ)^σ). We establish the integral
of this marginal on any nonnegative type interval, including
an interval crossing the top-up boundary. Its monotonicity in q
is weak single crossing. The envelope transfer implements any
nonnegative monotone quantity schedule with integrable marginal.

The necessity of the nonseparable envelope for all IC competitors,
and the expected-profit identity for those competitors, remain
separate. No claim of full Proposition 7 optimality in this file.
-/

open MeasureTheory Set

namespace BBS2026
namespace Lemma4Replication
noncomputable section

open Proposition7Replication

def typeMarginal (θ σ δ cF q : ℝ) : ℝ :=
  max 0 (q ^ δ - fringeTarget θ σ cF ^ σ)

theorem typeMarginal_nonneg (θ σ δ cF q : ℝ) :
    0 ≤ typeMarginal θ σ δ cF q := le_max_left _ _

theorem typeMarginal_quantity_mono (θ σ δ cF q r : ℝ)
    (hδ : 0 < δ) (hq : 0 ≤ q) (hqr : q ≤ r) :
    typeMarginal θ σ δ cF q ≤ typeMarginal θ σ δ cF r := by
  unfold typeMarginal
  exact max_le_max le_rfl (sub_le_sub_right (Real.rpow_le_rpow hq hqr hδ.le) _)

theorem fringeTarget_continuous (σ cF : ℝ) (hσ : ValidSigma σ) :
    Continuous (fun θ => fringeTarget θ σ cF) := by
  unfold fringeTarget
  exact (Real.continuous_rpow_const (one_div_nonneg.mpr (sub_nonneg.mpr hσ.2.le))).comp
    ((continuous_id.mul continuous_const).div_const cF)

theorem deterrenceQuantity_continuous (σ δ cF : ℝ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) :
    Continuous (fun θ => deterrenceQuantity θ σ δ cF) := by
  unfold deterrenceQuantity
  exact (Real.continuous_rpow_const
    (div_nonneg hσ.1.le (mul_nonneg (sub_nonneg.mpr hσ.2.le) hδ.le))).comp
    ((continuous_id.mul continuous_const).div_const cF)

theorem typeMarginal_continuous (σ δ cF q : ℝ) (hσ : ValidSigma σ) :
    Continuous (fun θ => typeMarginal θ σ δ cF q) := by
  unfold typeMarginal
  exact continuous_const.max (continuous_const.sub
    ((Real.continuous_rpow_const hσ.1.le).comp (fringeTarget_continuous σ cF hσ)))

theorem buyerPayoff_low (θ σ δ cF q : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (hq : q ≤ deterrenceQuantity θ σ δ cF) :
    normalizedBuyerPayoff θ σ δ cF q = cF * leaderMass σ δ q := by
  rcases eq_or_lt_of_le hq with he | hlt
  · subst q
    unfold normalizedBuyerPayoff
    rw [if_neg (lt_irrefl _)]
    have h := profit_boundary θ 0 σ δ cF 0 hθ hσ hδ hcF
    simpa [highProfit, lowProfit] using h
  · exact if_pos hlt

theorem typeMarginal_low (θ σ δ cF q : ℝ)
    (hθ : 0 ≤ θ) (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (hq : 0 ≤ q) (hcut : q ≤ deterrenceQuantity θ σ δ cF) :
    typeMarginal θ σ δ cF q = 0 := by
  have ha : 0 ≤ deterrenceQuantity θ σ δ cF := hq.trans hcut
  have hp := leaderMass_power σ δ (deterrenceQuantity θ σ δ cF) hσ.1 ha
  rw [deterrenceQuantity_mass θ σ δ cF hθ hσ hδ hcF] at hp
  unfold typeMarginal
  rw [hp, max_eq_left (sub_nonpos.mpr (Real.rpow_le_rpow hq hcut hδ.le))]

theorem typeMarginal_high (θ σ δ cF q : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (hcut : deterrenceQuantity θ σ δ cF ≤ q) :
    typeMarginal θ σ δ cF q = q ^ δ - fringeTarget θ σ cF ^ σ := by
  unfold typeMarginal
  exact max_eq_right (sub_nonneg.mpr
    (highQuantity_power_ge θ σ δ cF q hθ hσ hδ hcF hcut))

/-- The fixed-quantity type-envelope identity. Split at the
continuous monotone deterrence boundary instead of assuming
global differentiability of the piecewise payoff. -/
theorem buyerPayoff_type_integral (x y σ δ cF q : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hσ : ValidSigma σ)
    (hδ : 0 < δ) (hcF : 0 < cF) (hq : 0 ≤ q) :
    normalizedBuyerPayoff y σ δ cF q - normalizedBuyerPayoff x σ δ cF q =
      ∫ θ in x..y, typeMarginal θ σ δ cF q := by
  have hi := typeMarginal_continuous σ δ cF q hσ
  have high (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
      (hb : deterrenceQuantity b σ δ cF ≤ q) :
      normalizedBuyerPayoff b σ δ cF q - normalizedBuyerPayoff a σ δ cF q =
        ∫ θ in a..b, typeMarginal θ σ δ cF q := by
    have ha' := (deterrenceQuantity_mono a b σ δ cF ha hab hσ hδ hcF).trans hb
    unfold normalizedBuyerPayoff
    rw [if_neg (not_lt_of_ge hb), if_neg (not_lt_of_ge ha')]
    have he : (∫ θ in a..b, typeMarginal θ σ δ cF q) =
        ∫ θ in a..b, q ^ δ - fringeTarget θ σ cF ^ σ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le hab] at hθ
      exact typeMarginal_high θ σ δ cF q (ha.trans hθ.1) hσ hδ hcF
        ((deterrenceQuantity_mono θ b σ δ cF (ha.trans hθ.1) hθ.2 hσ hδ hcF).trans hb)
    rw [he]
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro θ hθ
      rw [uIcc_of_le hab] at hθ
      have hlin := (hasDerivAt_id θ).mul_const (q ^ δ)
      simpa only [id_eq, one_mul] using hlin.fun_sub
        (outsideOption_hasDerivAt θ σ cF (ha.trans hθ.1) hσ hcF)
    · exact (continuous_const.sub
        ((Real.continuous_rpow_const hσ.1.le).comp
          (fringeTarget_continuous σ cF hσ))).intervalIntegrable a b
  have low (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
      (hcut : q ≤ deterrenceQuantity a σ δ cF) :
      normalizedBuyerPayoff b σ δ cF q - normalizedBuyerPayoff a σ δ cF q =
        ∫ θ in a..b, typeMarginal θ σ δ cF q := by
    have hb := hcut.trans (deterrenceQuantity_mono a b σ δ cF ha hab hσ hδ hcF)
    rw [buyerPayoff_low b σ δ cF q (ha.trans hab) hσ hδ hcF hb,
      buyerPayoff_low a σ δ cF q ha hσ hδ hcF hcut, sub_self]
    have he : (∫ θ in a..b, typeMarginal θ σ δ cF q) = ∫ _ in a..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [uIcc_of_le hab] at hθ
      exact typeMarginal_low θ σ δ cF q (ha.trans hθ.1) hσ hδ hcF hq
        (hcut.trans (deterrenceQuantity_mono a θ σ δ cF ha hθ.1 hσ hδ hcF))
    rw [he, intervalIntegral.integral_const, smul_zero]
  by_cases hh : deterrenceQuantity y σ δ cF ≤ q
  · exact high x y hx hxy hh
  by_cases hl : q ≤ deterrenceQuantity x σ δ cF
  · exact low x y hx hxy hl
  have hm : q ∈ Icc (deterrenceQuantity x σ δ cF) (deterrenceQuantity y σ δ cF) :=
    ⟨le_of_not_ge hl, le_of_not_ge hh⟩
  obtain ⟨z, hz, hzq⟩ := intermediate_value_Icc hxy
    (deterrenceQuantity_continuous σ δ cF hσ hδ).continuousOn hm
  have h1 := high x z hx hz.1 (le_of_eq hzq)
  have h2 := low z y (hx.trans hz.1) hz.2 (le_of_eq hzq.symm)
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (μ := volume) x z) (hi.intervalIntegrable (μ := volume) z y)
  linarith

end
end Lemma4Replication

namespace Proposition7Replication
noncomputable section

open Lemma4Replication ScreeningReplication

def IsFringeIC (σ δ cF : ℝ) (q t : ℝ → ℝ) : Prop :=
  ∀ θ ∈ typeSet, ∀ r ∈ typeSet,
    normalizedBuyerPayoff θ σ δ cF (q r) - t r ≤
      normalizedBuyerPayoff θ σ δ cF (q θ) - t θ

def IsFringeIR (σ δ cF : ℝ) (q t : ℝ → ℝ) : Prop :=
  ∀ θ ∈ typeSet, 0 ≤ normalizedBuyerPayoff θ σ δ cF (q θ) - t θ

def fringeRent (σ δ cF : ℝ) (q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..θ, typeMarginal r σ δ cF (q r)

def fringeTransfer (σ δ cF : ℝ) (q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  normalizedBuyerPayoff θ σ δ cF (q θ) - fringeRent σ δ cF q θ

/-- Sufficient IC/IR: weak single crossing and the envelope
transfer, with the integrability of the diagonal marginal explicit. -/
theorem fringeEnvelope_implements (σ δ cF : ℝ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (q : ℝ → ℝ) (hq : ∀ θ ∈ typeSet, 0 ≤ q θ)
    (hm : MonotoneOn q typeSet)
    (hi : ∀ a b : ℝ, a ∈ typeSet → b ∈ typeSet → a ≤ b →
      IntervalIntegrable (fun r => typeMarginal r σ δ cF (q r)) volume a b) :
    IsFringeIC σ δ cF q (fringeTransfer σ δ cF q) ∧
      IsFringeIR σ δ cF q (fringeTransfer σ δ cF q) := by
  have h0 : (0 : ℝ) ∈ typeSet := by norm_num [typeSet]
  have hb (a b : ℝ) (ha : a ∈ typeSet) (hb : b ∈ typeSet) (hab : a ≤ b) :
      (normalizedBuyerPayoff b σ δ cF (q a) -
        normalizedBuyerPayoff a σ δ cF (q a) ≤
          fringeRent σ δ cF q b - fringeRent σ δ cF q a) ∧
      (fringeRent σ δ cF q b - fringeRent σ δ cF q a ≤
        normalizedBuyerPayoff b σ δ cF (q b) -
          normalizedBuyerPayoff a σ δ cF (q b)) := by
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hi 0 a h0 ha ha.1) (hi a b ha hb hab)
    have hlow := intervalIntegral.integral_mono_on hab
      ((typeMarginal_continuous σ δ cF (q a) hσ).intervalIntegrable a b)
      (hi a b ha hb hab)
      (fun r hr => typeMarginal_quantity_mono r σ δ cF (q a) (q r) hδ (hq a ha)
        (hm ha ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩ hr.1))
    have hupp := intervalIntegral.integral_mono_on hab (hi a b ha hb hab)
      ((typeMarginal_continuous σ δ cF (q b) hσ).intervalIntegrable a b)
      (fun r hr => typeMarginal_quantity_mono r σ δ cF (q r) (q b) hδ
        (hq r ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩)
        (hm ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩ hb hr.2))
    rw [buyerPayoff_type_integral a b σ δ cF (q a) ha.1 hab hσ hδ hcF (hq a ha),
      buyerPayoff_type_integral a b σ δ cF (q b) ha.1 hab hσ hδ hcF (hq b hb)]
    unfold fringeRent
    constructor <;> linarith
  constructor
  · intro θ hθ r hr
    unfold fringeTransfer
    rcases le_total r θ with h | h
    · have h' := (hb r θ hr hθ h).1
      linarith
    · have h' := (hb θ r hθ hr h).2
      linarith
  · intro θ hθ
    have h := intervalIntegral.integral_nonneg (μ := volume) hθ.1
      (fun r _ => typeMarginal_nonneg r σ δ cF (q r))
    unfold fringeTransfer fringeRent
    linarith

/-- The virtual-profit integrand in (32) is exactly the two
branches in (45), not a newly specified objective. -/
theorem virtualProfit_eq_payoff_marginal (θ h σ δ cF cL q : ℝ)
    (hθ : 0 ≤ θ) (hσ : ValidSigma σ) (hδ : 0 < δ)
    (hcF : 0 < cF) (hq : 0 ≤ q) :
    leaderVirtualProfit θ h σ δ cF cL q =
      normalizedBuyerPayoff θ σ δ cF q - cL * q -
        h * typeMarginal θ σ δ cF q := by
  unfold leaderVirtualProfit normalizedBuyerPayoff
  by_cases ht : q < deterrenceQuantity θ σ δ cF
  · rw [if_pos ht, if_pos ht, typeMarginal_low θ σ δ cF q hθ hσ hδ hcF hq ht.le]
    unfold lowProfit
    ring
  · rw [if_neg ht, if_neg ht, typeMarginal_high θ σ δ cF q hθ hσ hδ hcF (le_of_not_gt ht)]
    unfold highProfit
    ring

/-- The diagonal marginal is integrable on every type subinterval:
both power terms are monotone, and taking the positive part preserves
interval integrability. This discharges the analytic obligation in
fringeEnvelope_implements for a nonnegative monotone schedule. -/
theorem fringeMarginal_integrable (σ δ cF : ℝ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (q : ℝ → ℝ) (hq : ∀ θ ∈ typeSet, 0 ≤ q θ)
    (hm : MonotoneOn q typeSet)
    (a b : ℝ) (ha : a ∈ typeSet) (hb : b ∈ typeSet) (hab : a ≤ b) :
    IntervalIntegrable (fun r => typeMarginal r σ δ cF (q r)) volume a b := by
  have hqpow : MonotoneOn (fun r => q r ^ δ) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx y hy hxy
    have hx' : x ∈ typeSet := ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
    have hy' : y ∈ typeSet := ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩
    exact Real.rpow_le_rpow (hq x hx') (hm hx' hy' hxy) hδ.le
  have hfringe : Continuous (fun r => fringeTarget r σ cF ^ σ) :=
    (Real.continuous_rpow_const hσ.1.le).comp (fringeTarget_continuous σ cF hσ)
  have hd : IntervalIntegrable (fun r => q r ^ δ - fringeTarget r σ cF ^ σ)
      volume a b := hqpow.intervalIntegrable.sub (hfringe.intervalIntegrable a b)
  have hs := (hd.add hd.abs).div_const 2
  refine hs.congr ?_
  intro r hr
  unfold typeMarginal
  let z := q r ^ δ - fringeTarget r σ cF ^ σ
  change (z + |z|) / 2 = max 0 z
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h, max_eq_right h]
    ring
  · rw [abs_of_nonpos h, max_eq_left h]
    ring

/-- Under MHR the pointwise leader candidate is feasible, monotone,
IC/IR with its envelope transfer, and dominates every quantity
in the relaxed virtual-profit problem. Global optimality among
all mechanisms still needs the necessary envelope/profit identity. -/
theorem pointwiseFringeMenu_ICIR (h : ℝ → ℝ) (σ δ cF cL : ℝ)
    (hh : ∀ θ ∈ typeSet, 0 ≤ h θ) (hm : AntitoneOn h typeSet)
    (hσ : ValidSigma σ) (hδ : ValidSigma δ) (hsδ : σ ≤ δ)
    (hcF : 0 < cF) (hcL : 0 < cL) :
    let q := fun θ => pointwiseQuantity θ (h θ) σ δ cF cL
    IsFringeIC σ δ cF q (fringeTransfer σ δ cF q) ∧
      IsFringeIR σ δ cF q (fringeTransfer σ δ cF q) ∧
      MonotoneOn q typeSet ∧
      (∀ θ ∈ typeSet, ∀ y : ℝ, 0 ≤ y →
        leaderVirtualProfit θ (h θ) σ δ cF cL y ≤
        leaderVirtualProfit θ (h θ) σ δ cF cL (q θ)) := by
  dsimp only
  let q := fun θ => pointwiseQuantity θ (h θ) σ δ cF cL
  have hn : ∀ θ ∈ typeSet, 0 ≤ q θ := fun θ ht =>
    (pointwiseQuantity_optimal θ (h θ) σ δ cF cL ht.1 hσ hδ hsδ hcF hcL).1
  have hq : MonotoneOn q typeSet := by
    intro x hx y hy hxy
    exact pointwiseQuantity_type_mono x y (h x) (h y) σ δ cF cL hx.1 hxy
      (hh y hy) (hm hx hy hxy) hσ hδ hsδ hcF hcL
  obtain ⟨hic, hir⟩ := fringeEnvelope_implements σ δ cF hσ hδ.1 hcF q hn hq
    (fringeMarginal_integrable σ δ cF hσ hδ.1 hcF q hn hq)
  exact ⟨hic, hir, hq, fun θ ht =>
    (pointwiseQuantity_optimal θ (h θ) σ δ cF cL ht.1 hσ hδ hsδ hcF hcL).2⟩

end
end Proposition7Replication
end BBS2026

#print axioms BBS2026.Lemma4Replication.typeMarginal_nonneg
#print axioms BBS2026.Lemma4Replication.typeMarginal_quantity_mono
#print axioms BBS2026.Lemma4Replication.fringeTarget_continuous
#print axioms BBS2026.Lemma4Replication.deterrenceQuantity_continuous
#print axioms BBS2026.Lemma4Replication.typeMarginal_continuous
#print axioms BBS2026.Lemma4Replication.buyerPayoff_low
#print axioms BBS2026.Lemma4Replication.typeMarginal_low
#print axioms BBS2026.Lemma4Replication.typeMarginal_high
#print axioms BBS2026.Lemma4Replication.buyerPayoff_type_integral
#print axioms BBS2026.Proposition7Replication.fringeEnvelope_implements
#print axioms BBS2026.Proposition7Replication.virtualProfit_eq_payoff_marginal

#print axioms BBS2026.Proposition7Replication.fringeMarginal_integrable
#print axioms BBS2026.Proposition7Replication.pointwiseFringeMenu_ICIR
