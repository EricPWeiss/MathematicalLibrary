import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.LeaderFringeOptimizationLemmas

/-!
# BBS2026 — REP-PROP07: threshold and monotonicity ingredients

Source: arXiv:2502.07736v2, equations (30), (32), (45)–(49),
Appendix A proof of Proposition 7.

The paper's high-region virtual-profit term uses ψ'(θ). Verify
ψ'(θ) = fringeTarget(θ)^σ. Under monotone hazard rate the
nonnegative inverse hazard h is antitone; the monopoly and
deterrence candidates are monotone. The relaxed leader profit
is weakly increasing in θ at each fixed q, and therefore entry
at positive virtual profit is an upper set.

The pointwise maximizing selection is monotone. A complete
replication still needs the nonseparable envelope/revenue argument,
the exact cutoff equations and boundary/tie convention audit.
-/

namespace BBS2026
namespace Lemma4Replication
noncomputable section

open Proposition5Replication

theorem outsideOption_hasDerivAt (θ σ cF : ℝ)
    (hθ : 0 ≤ θ) (hσ : ValidSigma σ) (hcF : 0 < cF) :
    HasDerivAt (fun t => outsideOption t σ cF)
      (fringeTarget θ σ cF ^ σ) θ := by
  have he : 1 ≤ 1 / (1 - σ) :=
    (le_div_iff₀ (sub_pos.mpr hσ.2)).2 (by linarith [hσ.1])
  have hd := (Real.hasDerivAt_rpow_const (x := θ) (p := 1 / (1 - σ))
    (Or.inr he)).const_mul ((1 - σ) * (σ / cF) ^ (σ / (1 - σ)))
  have heq : ((1 - σ) * (σ / cF) ^ (σ / (1 - σ))) *
      ((1 / (1 - σ)) * θ ^ (1 / (1 - σ) - 1)) =
        fringeTarget θ σ cF ^ σ := by
    rw [fringeTarget_quality θ σ cF hθ hσ hcF]
    unfold efficientQuality
    rw [show θ * σ / cF = θ * (σ / cF) by ring,
      Real.mul_rpow hθ (div_nonneg hσ.1.le hcF.le),
      show (1 / (1 - σ) : ℝ) - 1 = σ / (1 - σ) by
        field_simp [ne_of_gt (sub_pos.mpr hσ.2)] <;> ring]
    field_simp [ne_of_gt (sub_pos.mpr hσ.2)] <;> ring
  exact heq ▸ hd

theorem fringeTarget_mono (x y σ cF : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hσ : ValidSigma σ) (hcF : 0 < cF) :
    fringeTarget x σ cF ≤ fringeTarget y σ cF := by
  unfold fringeTarget
  exact Real.rpow_le_rpow (div_nonneg (mul_nonneg hx hσ.1.le) hcF.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxy hσ.1.le) hcF.le)
    (one_div_nonneg.mpr (sub_nonneg.mpr hσ.2.le))

theorem deterrenceQuantity_mono (x y σ δ cF : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hσ : ValidSigma σ)
    (hδ : 0 < δ) (hcF : 0 < cF) :
    deterrenceQuantity x σ δ cF ≤ deterrenceQuantity y σ δ cF := by
  unfold deterrenceQuantity
  exact Real.rpow_le_rpow (div_nonneg (mul_nonneg hx hσ.1.le) hcF.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxy hσ.1.le) hcF.le)
    (div_nonneg hσ.1.le (mul_nonneg (sub_nonneg.mpr hσ.2.le) hδ.le))

/-- The upper envelope outside option satisfies its revealed
optimality slope bound, including at the zero type. -/
theorem outsideOption_diff_upper (x y σ cF : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hσ : ValidSigma σ) (hcF : 0 < cF) :
    outsideOption y σ cF - outsideOption x σ cF ≤
      (y - x) * fringeTarget y σ cF ^ σ := by
  have hy : 0 ≤ y := hx.trans hxy
  have h := fringeTarget_maximizes x σ cF (fringeTarget y σ cF)
    hx hσ hcF (fringeTarget_nonneg y σ cF hy hσ hcF)
  rw [outsideOption_eq x σ cF hx hσ hcF] at h
  rw [← outsideOption_eq y σ cF hy hσ hcF]
  linarith

end
end Lemma4Replication

namespace Proposition7Replication
noncomputable section
open Lemma4Replication

theorem highQuantity_power_ge (θ σ δ cF q : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF)
    (hq : deterrenceQuantity θ σ δ cF ≤ q) :
    fringeTarget θ σ cF ^ σ ≤ q ^ δ := by
  have ha : 0 ≤ deterrenceQuantity θ σ δ cF :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg hθ hσ.1.le) hcF.le) _
  have h := leaderMass_power σ δ (deterrenceQuantity θ σ δ cF) hσ.1 ha
  rw [deterrenceQuantity_mass θ σ δ cF hθ hσ hδ hcF] at h
  rw [h]
  exact Real.rpow_le_rpow ha hq hδ.le

/-- At a quantity above the boundary the buyer's normalized value
cannot exceed the fringe replacement value; the virtual deduction
is nonnegative for a nonnegative inverse hazard. -/
theorem highProfit_le_low (θ h σ δ cF cL q : ℝ)
    (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hσ : ValidSigma σ)
    (hδ : 0 < δ) (hcF : 0 < cF) (hq : 0 ≤ q)
    (hcut : deterrenceQuantity θ σ δ cF ≤ q) :
    highProfit θ h σ δ cF cL q ≤ lowProfit σ δ cF cL q := by
  have h := fringeTarget_maximizes θ σ cF (leaderMass σ δ q)
    hθ hσ hcF (Real.rpow_nonneg hq _)
  rw [leaderMass_power σ δ q hσ.1 hq, outsideOption_eq θ σ cF hθ hσ hcF] at h
  have hp := highQuantity_power_ge θ σ δ cF q hθ hσ hδ hcF hcut
  have hh' := mul_nonneg hh (sub_nonneg.mpr hp)
  unfold highProfit lowProfit
  linarith

/-- The relaxed leader profit is increasing in type for a fixed
quantity when the inverse hazard is nonnegative and antitone. -/
theorem leaderVirtualProfit_type_mono (x y hx hy σ δ cF cL q : ℝ)
    (hxpos : 0 ≤ x) (hxy : x ≤ y) (hhy : 0 ≤ hy) (hhxy : hy ≤ hx)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF) (hq : 0 ≤ q) :
    leaderVirtualProfit x hx σ δ cF cL q ≤
      leaderVirtualProfit y hy σ δ cF cL q := by
  have hypos : 0 ≤ y := hxpos.trans hxy
  have hhat := deterrenceQuantity_mono x y σ δ cF hxpos hxy hσ hδ hcF
  unfold leaderVirtualProfit
  by_cases h1 : q < deterrenceQuantity x σ δ cF
  · rw [if_pos h1, if_pos (h1.trans_le hhat)]
  · rw [if_neg h1]
    by_cases h2 : q < deterrenceQuantity y σ δ cF
    · rw [if_pos h2]
      exact highProfit_le_low x hx σ δ cF cL q hxpos (hhy.trans hhxy)
        hσ hδ hcF hq (le_of_not_gt h1)
    · rw [if_neg h2]
      have hp := highQuantity_power_ge y σ δ cF q hypos hσ hδ hcF (le_of_not_gt h2)
      have hB := fringeTarget_mono x y σ cF hxpos hxy hσ hcF
      have hBp := Real.rpow_le_rpow (fringeTarget_nonneg x σ cF hxpos hσ hcF) hB hσ.1.le
      have hψ := outsideOption_diff_upper x y σ cF hxpos hxy hσ hcF
      have hA := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hp)
      have hH := mul_nonneg (sub_nonneg.mpr hhxy) (sub_nonneg.mpr hp)
      have hM := mul_nonneg (hhy.trans hhxy) (sub_nonneg.mpr hBp)
      unfold highProfit
      linarith only [hψ, hA, hH, hM]

theorem upperCandidate_type_mono (x y hx hy σ δ cF cL : ℝ)
    (hxpos : 0 ≤ x) (hxy : x ≤ y) (hhxy : hy ≤ hx)
    (hσ : ValidSigma σ) (hδ : ValidSigma δ)
    (hcF : 0 < cF) (hcL : 0 < cL) :
    upperCandidate x hx σ δ cF cL ≤ upperCandidate y hy σ δ cF cL := by
  unfold upperCandidate monopolyQuantity
  apply max_le_max
  · exact deterrenceQuantity_mono x y σ δ cF hxpos hxy hσ hδ.1 hcF
  · exact fringeTarget_mono _ _ δ cL (le_max_left _ _)
      (max_le_max le_rfl (sub_le_sub hxy hhxy)) hδ hcL

/-- Monotonicity of the pointwise maximizing quantity under MHR.
Entry uses the zero allocation at exact profit ties. -/
theorem pointwiseQuantity_type_mono (x y hx hy σ δ cF cL : ℝ)
    (hxpos : 0 ≤ x) (hxy : x ≤ y) (hhy : 0 ≤ hy) (hhxy : hy ≤ hx)
    (hσ : ValidSigma σ) (hδ : ValidSigma δ) (hsδ : σ ≤ δ)
    (hcF : 0 < cF) (hcL : 0 < cL) :
    pointwiseQuantity x hx σ δ cF cL ≤ pointwiseQuantity y hy σ δ cF cL := by
  have hypos := hxpos.trans hxy
  let a := upperCandidate x hx σ δ cF cL
  let b := upperCandidate y hy σ δ cF cL
  have ha : 0 ≤ a := (show 0 ≤ deterrenceQuantity x σ δ cF from
    Real.rpow_nonneg (div_nonneg (mul_nonneg hxpos hσ.1.le) hcF.le) _).trans
      (le_max_left _ _)
  have ho := pointwiseQuantity_optimal y hy σ δ cF cL hypos hσ hδ hsδ hcF hcL
  by_cases h1 : leaderVirtualProfit x hx σ δ cF cL a ≤ 0
  · have he : pointwiseQuantity x hx σ δ cF cL = 0 := if_pos h1
    rw [he]
    exact ho.1
  · have he : pointwiseQuantity x hx σ δ cF cL = a := if_neg h1
    have hpos : 0 < leaderVirtualProfit y hy σ δ cF cL a :=
      (lt_of_not_ge h1).trans_le
        (leaderVirtualProfit_type_mono x y hx hy σ δ cF cL a hxpos hxy hhy hhxy
          hσ hδ.1 hcF ha)
    have h2 : ¬ leaderVirtualProfit y hy σ δ cF cL b ≤ 0 := by
      intro hn
      have hz : pointwiseQuantity y hy σ δ cF cL = 0 := if_pos hn
      have hh := ho.2 a ha
      rw [hz, leaderVirtualProfit_zero y hy σ δ cF cL hypos hσ hδ.1 hcF] at hh
      exact (not_lt_of_ge hh) hpos
    have he' : pointwiseQuantity y hy σ δ cF cL = b := if_neg h2
    rw [he, he']
    exact upperCandidate_type_mono x y hx hy σ δ cF cL hxpos hxy hhxy hσ hδ hcF hcL

end
end Proposition7Replication
end BBS2026

#print axioms BBS2026.Lemma4Replication.outsideOption_hasDerivAt
#print axioms BBS2026.Lemma4Replication.fringeTarget_mono
#print axioms BBS2026.Lemma4Replication.deterrenceQuantity_mono
#print axioms BBS2026.Lemma4Replication.outsideOption_diff_upper
#print axioms BBS2026.Proposition7Replication.highQuantity_power_ge
#print axioms BBS2026.Proposition7Replication.highProfit_le_low
#print axioms BBS2026.Proposition7Replication.leaderVirtualProfit_type_mono
#print axioms BBS2026.Proposition7Replication.upperCandidate_type_mono
#print axioms BBS2026.Proposition7Replication.pointwiseQuantity_type_mono
