import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.FringeScreeningLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.MonopolyProfitLemmas

/-!
# BBS2026 — REP-PROP07: necessary envelope under fringe competition

Source: arXiv:2502.07736v2, Section 6, equations (31)–(32),
Appendix A, pp. 38–39. The paper invokes standard screening
methods for the nonseparable normalized payoff.

We supply the omitted necessary-envelope argument using the actual
gross payoff (before subtracting the fringe outside option). Its
type derivative is the maximum of the leader quality and the
unconstrained fringe quality. It is increasing in type for fixed
leader quantity. IC then gives the supporting-slope inequalities
of a scalar quasilinear problem, whose envelope theorem is already
proved in ScreeningReplication. No global monotonicity of the actual
leader quantity is imposed on competing mechanisms: weak single
crossing permits indifference in the top-up region.
-/

open MeasureTheory Set MathEconLib ProbabilityTheory

namespace BBS2026
namespace Lemma4Replication
noncomputable section

def fringeSlope (θ σ cF : ℝ) : ℝ :=
  fringeTarget θ σ cF ^ σ

def grossSlope (θ σ δ cF q : ℝ) : ℝ :=
  max (q ^ δ) (fringeSlope θ σ cF)

def grossBuyerPayoff (θ σ δ cF q : ℝ) : ℝ :=
  normalizedBuyerPayoff θ σ δ cF q + outsideOption θ σ cF

theorem grossSlope_eq (θ σ δ cF q : ℝ) :
    grossSlope θ σ δ cF q = typeMarginal θ σ δ cF q + fringeSlope θ σ cF := by
  unfold grossSlope typeMarginal fringeSlope
  rcases le_total (q ^ δ) (fringeTarget θ σ cF ^ σ) with h | h
  · rw [max_eq_right h, max_eq_left (sub_nonpos.mpr h), zero_add]
  · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    ring

theorem fringeSlope_continuous (σ cF : ℝ) (hσ : ValidSigma σ) :
    Continuous (fun θ => fringeSlope θ σ cF) :=
  (Real.continuous_rpow_const hσ.1.le).comp (fringeTarget_continuous σ cF hσ)

theorem grossSlope_continuous (σ δ cF q : ℝ) (hσ : ValidSigma σ) :
    Continuous (fun θ => grossSlope θ σ δ cF q) :=
  continuous_const.max (fringeSlope_continuous σ cF hσ)

theorem fringeSlope_mono (x y σ cF : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hσ : ValidSigma σ) (hcF : 0 < cF) :
    fringeSlope x σ cF ≤ fringeSlope y σ cF := by
  unfold fringeSlope
  exact Real.rpow_le_rpow (fringeTarget_nonneg x σ cF hx hσ hcF)
    (fringeTarget_mono x y σ cF hx hxy hσ hcF) hσ.1.le

theorem grossSlope_type_mono (x y σ δ cF q : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hσ : ValidSigma σ) (hcF : 0 < cF) :
    grossSlope x σ δ cF q ≤ grossSlope y σ δ cF q :=
  max_le_max le_rfl (fringeSlope_mono x y σ cF hx hxy hσ hcF)

theorem outsideOption_type_integral (x y σ cF : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hσ : ValidSigma σ) (hcF : 0 < cF) :
    outsideOption y σ cF - outsideOption x σ cF =
      ∫ θ in x..y, fringeSlope θ σ cF := by
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro θ hθ
    rw [uIcc_of_le hxy] at hθ
    exact outsideOption_hasDerivAt θ σ cF (hx.trans hθ.1) hσ hcF
  · exact (fringeSlope_continuous σ cF hσ).intervalIntegrable x y

theorem grossBuyerPayoff_type_integral (x y σ δ cF q : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hσ : ValidSigma σ)
    (hδ : 0 < δ) (hcF : 0 < cF) (hq : 0 ≤ q) :
    grossBuyerPayoff y σ δ cF q - grossBuyerPayoff x σ δ cF q =
      ∫ θ in x..y, grossSlope θ σ δ cF q := by
  have h1 := buyerPayoff_type_integral x y σ δ cF q hx hxy hσ hδ hcF hq
  have h2 := outsideOption_type_integral x y σ cF hx hxy hσ hcF
  have h3 : (∫ θ in x..y, grossSlope θ σ δ cF q) =
      (∫ θ in x..y, typeMarginal θ σ δ cF q) +
      ∫ θ in x..y, fringeSlope θ σ cF := by
    simp_rw [grossSlope_eq]
    exact intervalIntegral.integral_add
      ((typeMarginal_continuous σ δ cF q hσ).intervalIntegrable x y)
      ((fringeSlope_continuous σ cF hσ).intervalIntegrable x y)
  unfold grossBuyerPayoff
  linarith

/-- Fixed-action gross payoff has the two convex supporting-slope bounds. -/
theorem grossBuyerPayoff_bounds (x y σ δ cF q : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hσ : ValidSigma σ)
    (hδ : 0 < δ) (hcF : 0 < cF) (hq : 0 ≤ q) :
    (y - x) * grossSlope x σ δ cF q ≤
      grossBuyerPayoff y σ δ cF q - grossBuyerPayoff x σ δ cF q ∧
    grossBuyerPayoff y σ δ cF q - grossBuyerPayoff x σ δ cF q ≤
      (y - x) * grossSlope y σ δ cF q := by
  rw [grossBuyerPayoff_type_integral x y σ δ cF q hx hxy hσ hδ hcF hq]
  have hi := (grossSlope_continuous σ δ cF q hσ).intervalIntegrable (μ := volume) x y
  have hl := intervalIntegral.integral_mono_on hxy
    (intervalIntegrable_const (c := grossSlope x σ δ cF q)) hi
    (fun r hr => grossSlope_type_mono x r σ δ cF q hx hr.1 hσ hcF)
  have hu := intervalIntegral.integral_mono_on hxy hi
    (intervalIntegrable_const (c := grossSlope y σ δ cF q))
    (fun r hr => grossSlope_type_mono r y σ δ cF q (hx.trans hr.1) hr.2 hσ hcF)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl hu
  exact ⟨hl, hu⟩

end
end Lemma4Replication

namespace Proposition7Replication
noncomputable section

open Lemma4Replication ScreeningReplication

def fringeUtility (σ δ cF : ℝ) (q t : ℝ → ℝ) (θ : ℝ) : ℝ :=
  normalizedBuyerPayoff θ σ δ cF (q θ) - t θ

def grossUtility (σ δ cF : ℝ) (q t : ℝ → ℝ) (θ : ℝ) : ℝ :=
  grossBuyerPayoff θ σ δ cF (q θ) - t θ

def grossSchedule (σ δ cF : ℝ) (q : ℝ → ℝ) (θ : ℝ) : ℝ :=
  grossSlope θ σ δ cF (q θ)

def syntheticTransfer (σ δ cF : ℝ) (q t : ℝ → ℝ) (θ : ℝ) : ℝ :=
  θ * grossSchedule σ δ cF q θ - grossUtility σ δ cF q t θ

theorem grossSchedule_nonneg (σ δ cF : ℝ) (q : ℝ → ℝ)
    (hq : ∀ θ ∈ typeSet, 0 ≤ q θ) :
    ∀ θ ∈ typeSet, 0 ≤ grossSchedule σ δ cF q θ := by
  intro θ hθ
  exact (Real.rpow_nonneg (hq θ hθ) δ).trans (le_max_left _ _)

/-- Gross supporting slopes of an IC menu themselves satisfy scalar IC.
The synthetic transfer is only an auxiliary proof device. -/
theorem syntheticTransfer_IC (σ δ cF : ℝ) (q t : ℝ → ℝ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (hq : ∀ θ ∈ typeSet, 0 ≤ q θ) (hic : IsFringeIC σ δ cF q t) :
    IsIC (grossSchedule σ δ cF q) (syntheticTransfer σ δ cF q t) := by
  intro θ hθ r hr
  have hdev := hic θ hθ r hr
  unfold syntheticTransfer grossSchedule grossUtility grossBuyerPayoff
  rcases le_total r θ with h | h
  · have hb := (grossBuyerPayoff_bounds r θ σ δ cF (q r) hr.1 h hσ hδ hcF (hq r hr)).1
    unfold grossBuyerPayoff at hb
    linarith only [hdev, hb]
  · have hb := (grossBuyerPayoff_bounds θ r σ δ cF (q r) hθ.1 h hσ hδ hcF (hq r hr)).2
    unfold grossBuyerPayoff at hb
    linarith only [hdev, hb]

theorem grossSchedule_monotone (σ δ cF : ℝ) (q t : ℝ → ℝ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (hq : ∀ θ ∈ typeSet, 0 ≤ q θ) (hic : IsFringeIC σ δ cF q t) :
    MonotoneOn (grossSchedule σ δ cF q) typeSet :=
  ic_quality_monotone _ _ (syntheticTransfer_IC σ δ cF q t hσ hδ hcF hq hic)

theorem fringeMarginal_integrable_of_IC (σ δ cF : ℝ) (q t : ℝ → ℝ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (hq : ∀ θ ∈ typeSet, 0 ≤ q θ) (hic : IsFringeIC σ δ cF q t)
    (a b : ℝ) (ha : a ∈ typeSet) (hb : b ∈ typeSet) (hab : a ≤ b) :
    IntervalIntegrable (fun r => typeMarginal r σ δ cF (q r)) volume a b := by
  have hm := grossSchedule_monotone σ δ cF q t hσ hδ hcF hq hic
  have hg : IntervalIntegrable (grossSchedule σ δ cF q) volume a b := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hm.mono (fun x hx => ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩)
  have hi := hg.sub ((fringeSlope_continuous σ cF hσ).intervalIntegrable a b)
  refine hi.congr ?_
  intro r _
  change grossSlope r σ δ cF (q r) - fringeSlope r σ cF =
    typeMarginal r σ δ cF (q r)
  rw [grossSlope_eq]
  ring

/-- Necessary envelope for all nonnegative IC menus, even if quantities
are not monotone in the weak single-crossing region. -/
theorem fringeIC_envelope (σ δ cF : ℝ) (q t : ℝ → ℝ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (hq : ∀ θ ∈ typeSet, 0 ≤ q θ) (hic : IsFringeIC σ δ cF q t)
    (θ : ℝ) (hθ : θ ∈ typeSet) :
    fringeUtility σ δ cF q t θ =
      fringeUtility σ δ cF q t 0 + fringeRent σ δ cF q θ := by
  have h := ic_envelope (grossSchedule σ δ cF q) (syntheticTransfer σ δ cF q t)
    (grossSchedule_nonneg σ δ cF q hq)
    (syntheticTransfer_IC σ δ cF q t hσ hδ hcF hq hic) θ hθ
  have h0 : (0 : ℝ) ∈ typeSet := by norm_num [typeSet]
  have hψ := outsideOption_type_integral 0 θ σ cF (le_refl 0) hθ.1 hσ hcF
  have hi : (∫ r in (0 : ℝ)..θ, grossSchedule σ δ cF q r) =
      fringeRent σ δ cF q θ + ∫ r in (0 : ℝ)..θ, fringeSlope r σ cF := by
    unfold grossSchedule fringeRent
    simp_rw [grossSlope_eq]
    exact intervalIntegral.integral_add
      (fringeMarginal_integrable_of_IC σ δ cF q t hσ hδ hcF hq hic 0 θ h0 hθ hθ.1)
      ((fringeSlope_continuous σ cF hσ).intervalIntegrable 0 θ)
  unfold envelopeRent at h
  rw [hi] at h
  unfold syntheticTransfer grossUtility grossBuyerPayoff at h
  unfold fringeUtility
  linarith only [h, hψ]

end
end Proposition7Replication
end BBS2026

#print axioms BBS2026.Lemma4Replication.grossSlope_eq
#print axioms BBS2026.Lemma4Replication.fringeSlope_continuous
#print axioms BBS2026.Lemma4Replication.grossSlope_continuous
#print axioms BBS2026.Lemma4Replication.fringeSlope_mono
#print axioms BBS2026.Lemma4Replication.grossSlope_type_mono
#print axioms BBS2026.Lemma4Replication.outsideOption_type_integral
#print axioms BBS2026.Lemma4Replication.grossBuyerPayoff_type_integral
#print axioms BBS2026.Lemma4Replication.grossBuyerPayoff_bounds
#print axioms BBS2026.Proposition7Replication.grossSchedule_nonneg
#print axioms BBS2026.Proposition7Replication.syntheticTransfer_IC
#print axioms BBS2026.Proposition7Replication.grossSchedule_monotone
#print axioms BBS2026.Proposition7Replication.fringeMarginal_integrable_of_IC
#print axioms BBS2026.Proposition7Replication.fringeIC_envelope
