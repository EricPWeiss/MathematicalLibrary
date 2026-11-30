import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.FringePayoffLemmas

/-!
# BBS2026 — REP-PROP07: Pointwise leader virtual profit

Source: arXiv:2502.07736v2, Section 6 (32)–(33), Appendix A
proof of Proposition 7, (45)–(49), pp. 38–39.
The low-quantity objective is convex and maximizes at 0 or the
deterrence boundary. Above the boundary it is a concave power
surplus, maximized at the boundary or the unconstrained monopoly
quantity. Compare the latter candidate with exclusion.

This is the pointwise optimization stage, not the full Proposition 7.
The cutoff classification under MHR and the IC/envelope derivation
for the normalized nonseparable buyer payoff are separate obligations.
The MHR single-crossing inequality is recorded below.
-/

namespace BBS2026
namespace Proposition7Replication
noncomputable section

open Lemma4Replication

def lowProfit (σ δ cF cL q : ℝ) : ℝ :=
  cF * leaderMass σ δ q - cL * q

def highProfit (θ h σ δ cF cL q : ℝ) : ℝ :=
  (θ - h) * q ^ δ - cL * q - outsideOption θ σ cF +
    h * fringeTarget θ σ cF ^ σ

def leaderVirtualProfit (θ h σ δ cF cL q : ℝ) : ℝ :=
  if q < deterrenceQuantity θ σ δ cF then lowProfit σ δ cF cL q
  else highProfit θ h σ δ cF cL q

def monopolyQuantity (θ h δ cL : ℝ) : ℝ :=
  fringeTarget (max 0 (θ - h)) δ cL

def upperCandidate (θ h σ δ cF cL : ℝ) : ℝ :=
  max (deterrenceQuantity θ σ δ cF) (monopolyQuantity θ h δ cL)

def pointwiseQuantity (θ h σ δ cF cL : ℝ) : ℝ :=
  let q := upperCandidate θ h σ δ cF cL
  if leaderVirtualProfit θ h σ δ cF cL q ≤ 0 then 0 else q

theorem lowProfit_zero (σ δ cF cL : ℝ) (hσ : 0 < σ) (hδ : 0 < δ) :
    lowProfit σ δ cF cL 0 = 0 := by
  unfold lowProfit leaderMass
  rw [Real.zero_rpow (ne_of_gt (div_pos hδ hσ)), mul_zero, mul_zero, sub_self]

/-- At the deterrence boundary the two branches of (45) agree. -/
theorem profit_boundary (θ h σ δ cF cL : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF) :
    highProfit θ h σ δ cF cL (deterrenceQuantity θ σ δ cF) =
      lowProfit σ δ cF cL (deterrenceQuantity θ σ δ cF) := by
  have hq : 0 ≤ deterrenceQuantity θ σ δ cF :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg hθ hσ.1.le) hcF.le) _
  have hm := deterrenceQuantity_mass θ σ δ cF hθ hσ hδ hcF
  have hp := leaderMass_power σ δ (deterrenceQuantity θ σ δ cF) hσ.1 hq
  rw [hm] at hp
  unfold highProfit lowProfit
  rw [hm, ← hp]
  have hv := outsideOption_eq θ σ cF hθ hσ hcF
  linarith

theorem leaderVirtualProfit_zero (θ h σ δ cF cL : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hδ : 0 < δ) (hcF : 0 < cF) :
    leaderVirtualProfit θ h σ δ cF cL 0 = 0 := by
  have hq : 0 ≤ deterrenceQuantity θ σ δ cF :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg hθ hσ.1.le) hcF.le) _
  unfold leaderVirtualProfit
  by_cases hp : 0 < deterrenceQuantity θ σ δ cF
  · rw [if_pos hp, lowProfit_zero σ δ cF cL hσ.1 hδ]
  · rw [if_neg hp]
    have hz : deterrenceQuantity θ σ δ cF = 0 := le_antisymm (le_of_not_gt hp) hq
    have hb := profit_boundary θ h σ δ cF cL hθ hσ hδ hcF
    rw [hz] at hb
    exact hb.trans (lowProfit_zero σ δ cF cL hσ.1 hδ)

/-- Convexity of (45) below the deterrence boundary: the endpoint
maximum dominates every intermediate quantity. -/
theorem lowProfit_endpoint (σ δ cF cL q a : ℝ)
    (hσ : 0 < σ) (hδ : σ ≤ δ) (hcF : 0 ≤ cF)
    (hq : 0 ≤ q) (hqa : q ≤ a) :
    lowProfit σ δ cF cL q ≤ max 0 (lowProfit σ δ cF cL a) := by
  have ha : 0 ≤ a := hq.trans hqa
  rcases eq_or_lt_of_le ha with hz | hp
  · have hq0 : q = 0 := le_antisymm (hqa.trans_eq hz.symm) hq
    rw [hq0, lowProfit_zero σ δ cF cL hσ (hσ.trans_le hδ)]
    exact le_max_left _ _
  have hr : 0 ≤ q / a := div_nonneg hq hp.le
  have hr1 : q / a ≤ 1 := (div_le_iff₀ hp).2 (by simpa using hqa)
  have he : 1 ≤ δ / σ := (le_div_iff₀ hσ).2 (by simpa using hδ)
  have hw := Real.rpow_le_self_of_le_one hr hr1 he
  rw [Real.div_rpow hq hp.le] at hw
  have hpow := (div_le_iff₀ (Real.rpow_pos_of_pos hp (δ / σ))).1 hw
  have hmul := mul_le_mul_of_nonneg_left hpow hcF
  have hchord : lowProfit σ δ cF cL q ≤ (q / a) * lowProfit σ δ cF cL a := by
    unfold lowProfit leaderMass
    have haeq : (q / a) * a = q := div_mul_cancel₀ q (ne_of_gt hp)
    calc
      cF * q ^ (δ / σ) - cL * q ≤
          cF * (q / a * a ^ (δ / σ)) - cL * q := sub_le_sub_right hmul _
      _ = _ := by
        calc
          _ = cF * (q / a * a ^ (δ / σ)) - cL * (q / a * a) := by rw [haeq]
          _ = _ := by ring
  exact hchord.trans (calc
    (q / a) * lowProfit σ δ cF cL a ≤
        (q / a) * max 0 (lowProfit σ δ cF cL a) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hr
    _ ≤ 1 * max 0 (lowProfit σ δ cF cL a) :=
      mul_le_mul_of_nonneg_right hr1 (le_max_left _ _)
    _ = _ := one_mul _)

/-- The upper-region candidate is the constrained optimum in (47).
Negative virtual types have the boundary as optimum. -/
theorem upperCandidate_maximizes (θ h σ δ cF cL q : ℝ)
    (hθ : 0 ≤ θ) (hσ : ValidSigma σ) (hδ : ValidSigma δ)
    (hcF : 0 < cF) (hcL : 0 < cL)
    (hq : deterrenceQuantity θ σ δ cF ≤ q) :
    highProfit θ h σ δ cF cL q ≤
      highProfit θ h σ δ cF cL (upperCandidate θ h σ δ cF cL) := by
  let a := deterrenceQuantity θ σ δ cF
  have ha : 0 ≤ a := Real.rpow_nonneg
    (div_nonneg (mul_nonneg hθ hσ.1.le) hcF.le) _
  by_cases hv : 0 ≤ θ - h
  · have hm : monopolyQuantity θ h δ cL = fringeTarget (θ - h) δ cL := by
      unfold monopolyQuantity
      rw [max_eq_right hv]
    have hmax : a + fringePurchase (θ - h) δ cL a =
        upperCandidate θ h σ δ cF cL := by
      unfold upperCandidate fringePurchase
      rw [hm]
      change a + max 0 (fringeTarget (θ - h) δ cL - a) =
        max a (fringeTarget (θ - h) δ cL)
      rcases le_total a (fringeTarget (θ - h) δ cL) with hle | hge
      · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_right hle]
        ring
      · rw [max_eq_left (sub_nonpos.mpr hge), max_eq_left hge, add_zero]
    have ho := (fringePurchase_optimal (θ - h) δ cL a hv hδ hcL ha).2
      (q - a) (sub_nonneg.mpr hq)
    unfold fringeObjective at ho
    rw [show a + (q - a) = q by ring, hmax] at ho
    unfold highProfit
    have hp : fringePurchase (θ - h) δ cL a =
        upperCandidate θ h σ δ cF cL - a := by linarith [hmax]
    rw [hp] at ho
    linarith
  · have hz : monopolyQuantity θ h δ cL = 0 := by
      unfold monopolyQuantity fringeTarget
      rw [max_eq_left (le_of_not_ge hv), zero_mul, zero_div,
        Real.zero_rpow (ne_of_gt (one_div_pos.mpr (sub_pos.mpr hδ.2)))]
    have he : upperCandidate θ h σ δ cF cL = a := by
      unfold upperCandidate
      rw [hz, max_eq_left ha]
    rw [he]
    have hp := Real.rpow_le_rpow ha hq hδ.1.le
    have hm := mul_le_mul_of_nonpos_left hp (le_of_not_ge hv)
    have hc := mul_le_mul_of_nonneg_left hq hcL.le
    unfold highProfit
    linarith

/-- All feasible quantities are dominated by exclusion or the
upper-region candidate. This is the pointwise part of the proof. -/
theorem pointwiseQuantity_optimal (θ h σ δ cF cL : ℝ)
    (hθ : 0 ≤ θ) (hσ : ValidSigma σ) (hδ : ValidSigma δ)
    (hsδ : σ ≤ δ) (hcF : 0 < cF) (hcL : 0 < cL) :
    0 ≤ pointwiseQuantity θ h σ δ cF cL ∧
      ∀ q : ℝ, 0 ≤ q → leaderVirtualProfit θ h σ δ cF cL q ≤
        leaderVirtualProfit θ h σ δ cF cL (pointwiseQuantity θ h σ δ cF cL) := by
  let a := deterrenceQuantity θ σ δ cF
  let b := upperCandidate θ h σ δ cF cL
  have ha : 0 ≤ a := Real.rpow_nonneg
    (div_nonneg (mul_nonneg hθ hσ.1.le) hcF.le) _
  have hab : a ≤ b := le_max_left _ _
  have hb : 0 ≤ b := ha.trans hab
  have hbprofit : leaderVirtualProfit θ h σ δ cF cL b =
      highProfit θ h σ δ cF cL b := if_neg (not_lt_of_ge hab)
  have hzero := leaderVirtualProfit_zero θ h σ δ cF cL hθ hσ hδ.1 hcF
  have hbound (q : ℝ) (hq : 0 ≤ q) :
      leaderVirtualProfit θ h σ δ cF cL q ≤
        max 0 (leaderVirtualProfit θ h σ δ cF cL b) := by
    unfold leaderVirtualProfit at *
    by_cases hqa : q < a
    · change (if q < a then _ else _) ≤ _
      rw [if_pos hqa]
      have hlow := lowProfit_endpoint σ δ cF cL q a hσ.1 hsδ hcF.le hq hqa.le
      have hright := upperCandidate_maximizes θ h σ δ cF cL a hθ hσ hδ hcF hcL le_rfl
      rw [profit_boundary θ h σ δ cF cL hθ hσ hδ.1 hcF] at hright
      exact hlow.trans (max_le_max le_rfl (hright.trans_eq hbprofit.symm))
    · rw [if_neg hqa]
      have hright := upperCandidate_maximizes θ h σ δ cF cL q
        hθ hσ hδ hcF hcL (le_of_not_gt hqa)
      exact (hright.trans_eq hbprofit.symm).trans (le_max_right _ _)
  change 0 ≤ (if leaderVirtualProfit θ h σ δ cF cL b ≤ 0 then 0 else b) ∧ _
  by_cases hpos : leaderVirtualProfit θ h σ δ cF cL b ≤ 0
  · have he : pointwiseQuantity θ h σ δ cF cL = 0 := if_pos hpos
    rw [if_pos hpos]
    refine ⟨le_rfl, ?_⟩
    intro q hq
    rw [he, hzero]
    exact (hbound q hq).trans_eq (max_eq_left hpos)
  · have he : pointwiseQuantity θ h σ δ cF cL = b := if_neg hpos
    rw [if_neg hpos]
    refine ⟨hb, ?_⟩
    intro q hq
    rw [he]
    exact (hbound q hq).trans_eq (max_eq_right (le_of_lt (lt_of_not_ge hpos)))

/-- The sublinear-power threshold comparison in (48) is single
crossing under nonnegative, decreasing inverse hazard.
This is the algebraic core of the MHR argument; the identification
of the paper's exact threshold coefficient is a separate step. -/
theorem mhr_sublinear_crossing (x y hx hy k p : ℝ)
    (hxy : x ≤ y) (hxpos : 0 < x)
    (hHaz : 0 ≤ hx) (hHazMono : hy ≤ hx)
    (hk : 0 ≤ k) (hp : p ≤ 1)
    (hcross : k * x ^ p < x - hx) :
    k * y ^ p < y - hy := by
  have hypos := hxpos.trans_le hxy
  let r := y / x
  have hr : 1 ≤ r := (le_div_iff₀ hxpos).2 (by simpa using hxy)
  have hrp : r ^ p ≤ r := Real.rpow_le_self_of_one_le hr hp
  have he : r * x = y := div_mul_cancel₀ y (ne_of_gt hxpos)
  have hpower : y ^ p = r ^ p * x ^ p := by
    rw [← Real.mul_rpow (zero_le_one.trans hr) hxpos.le, he]
  have hm : hy ≤ r * hx :=
    hHazMono.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hr) hHaz])
  calc
    k * y ^ p = k * (r ^ p * x ^ p) := by rw [hpower]
    _ ≤ r * (k * x ^ p) := by
      have h := mul_le_mul_of_nonneg_right hrp (mul_nonneg hk (Real.rpow_nonneg hxpos.le p))
      nlinarith only [h]
    _ < r * (x - hx) := mul_lt_mul_of_pos_left hcross (zero_lt_one.trans_le hr)
    _ ≤ y - hy := by
      rw [mul_sub, he]
      exact sub_le_sub_left hm _

end
end Proposition7Replication
end BBS2026

#print axioms BBS2026.Proposition7Replication.lowProfit_zero
#print axioms BBS2026.Proposition7Replication.profit_boundary
#print axioms BBS2026.Proposition7Replication.leaderVirtualProfit_zero
#print axioms BBS2026.Proposition7Replication.lowProfit_endpoint
#print axioms BBS2026.Proposition7Replication.upperCandidate_maximizes
#print axioms BBS2026.Proposition7Replication.pointwiseQuantity_optimal
#print axioms BBS2026.Proposition7Replication.mhr_sublinear_crossing
