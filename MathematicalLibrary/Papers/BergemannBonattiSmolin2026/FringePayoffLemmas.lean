import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.EfficientSurplusLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.MultiModelMassLemmas

/-!
# BBS2026 — REP-LEM04: Buyer payoff with competitive fringe

Source: arXiv:2502.07736v2, Section 6, (28)–(31),
Appendix A proof of Lemma 4, (43)–(44), p. 38.
With zero fringe fine-tuning returns, total transformed quality is
a + qF, where a = qL^(δ/σ), δ = σ + σ̂L.
The unconstrained total is (θσ/cF)^(1/(1-σ)); the constraint
qF ≥ 0 truncates it at a. Reuse the proved scalar power maximizer
and the concave tangent inequality for the constrained region.

The formulas in (30), (43), and (44) divide by cF. We explicitly
restrict this proof to cF > 0. The paper's earlier allowance cF = 0
requires a separate audit: positive types have unbounded fringe
demand with free tokens and no upper bound. This is not silently
treated as a finite outside option.
-/

namespace BBS2026
namespace Lemma4Replication
noncomputable section

open Proposition5Replication

def fringeTarget (θ σ cF : ℝ) : ℝ :=
  (θ * σ / cF) ^ (1 / (1 - σ))

def leaderMass (σ δ q : ℝ) : ℝ := q ^ (δ / σ)

def deterrenceQuantity (θ σ δ cF : ℝ) : ℝ :=
  (θ * σ / cF) ^ (σ / ((1 - σ) * δ))

def outsideOption (θ σ cF : ℝ) : ℝ :=
  efficientSurplus θ σ cF

def fringeObjective (θ σ cF a x : ℝ) : ℝ :=
  θ * (a + x) ^ σ - cF * x

def fringePurchase (θ σ cF a : ℝ) : ℝ :=
  max 0 (fringeTarget θ σ cF - a)

def normalizedBuyerPayoff (θ σ δ cF q : ℝ) : ℝ :=
  if q < deterrenceQuantity θ σ δ cF then
    cF * leaderMass σ δ q
  else θ * q ^ δ - outsideOption θ σ cF

theorem fringeTarget_nonneg (θ σ cF : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hc : 0 < cF) :
    0 ≤ fringeTarget θ σ cF :=
  Real.rpow_nonneg (div_nonneg (mul_nonneg hθ hσ.1.le) hc.le) _

theorem fringeTarget_power (θ σ cF : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hc : 0 < cF) :
    fringeTarget θ σ cF ^ (1 - σ) = θ * σ / cF := by
  unfold fringeTarget
  rw [← Real.rpow_mul (div_nonneg (mul_nonneg hθ hσ.1.le) hc.le),
    show (1 / (1 - σ)) * (1 - σ) = 1 by
      exact div_mul_cancel₀ 1 (ne_of_gt (sub_pos.mpr hσ.2)),
    Real.rpow_one]

theorem fringeTarget_quality (θ σ cF : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hc : 0 < cF) :
    fringeTarget θ σ cF ^ σ = efficientQuality θ σ cF := by
  unfold fringeTarget efficientQuality
  rw [← Real.rpow_mul (div_nonneg (mul_nonneg hθ hσ.1.le) hc.le)]
  congr 1
  ring

theorem transformedSurplus_eq (θ σ cF v : ℝ) (hσ : 0 < σ)
    (hv : 0 ≤ v) :
    modelSurplus θ σ cF (v ^ σ) = θ * v ^ σ - cF * v := by
  unfold modelSurplus qualityCost
  rw [← Real.rpow_mul hv, show σ * (1 / σ) = 1 by field_simp [ne_of_gt hσ],
    Real.rpow_one]

/-- Unconstrained optimum (43), in total transformed-quality units. -/
theorem fringeTarget_maximizes (θ σ cF v : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hc : 0 < cF) (hv : 0 ≤ v) :
    θ * v ^ σ - cF * v ≤
      θ * fringeTarget θ σ cF ^ σ - cF * fringeTarget θ σ cF := by
  rw [← transformedSurplus_eq θ σ cF v hσ.1 hv,
    ← transformedSurplus_eq θ σ cF _ hσ.1 (fringeTarget_nonneg θ σ cF hθ hσ hc),
    fringeTarget_quality θ σ cF hθ hσ hc]
  exact efficientQuality_maximizes θ σ cF (v ^ σ) hθ hσ.1 hσ.2 hc
    (Real.rpow_nonneg hv _)

/-- Equation (44), evaluated at the unconstrained optimum. -/
theorem outsideOption_eq (θ σ cF : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hc : 0 < cF) :
    θ * fringeTarget θ σ cF ^ σ - cF * fringeTarget θ σ cF =
      outsideOption θ σ cF := by
  rw [← transformedSurplus_eq θ σ cF _ hσ.1 (fringeTarget_nonneg θ σ cF hθ hσ hc),
    fringeTarget_quality θ σ cF hθ hσ hc]
  exact efficientQuality_surplus θ σ cF hθ hσ.1 hσ.2 hc

/-- Above the unconstrained total, further purchases cannot help. -/
theorem fringeObjective_noTopUp (θ σ cF a x : ℝ)
    (hθ : 0 ≤ θ) (hσ : ValidSigma σ) (hc : 0 < cF)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hcut : fringeTarget θ σ cF ≤ a) :
    fringeObjective θ σ cF a x ≤ fringeObjective θ σ cF a 0 := by
  by_cases hz : θ = 0
  · subst θ
    unfold fringeObjective
    simp only [zero_mul, zero_sub, mul_zero, sub_zero]
    exact neg_nonpos.mpr (mul_nonneg hc.le hx)
  have ht : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hz)
  have hb : 0 < fringeTarget θ σ cF :=
    Real.rpow_pos_of_pos (div_pos (mul_pos ht hσ.1) hc) _
  have hap : 0 < a := hb.trans_le hcut
  have hσ' : ValidSigma (1 - σ) := ⟨sub_pos.mpr hσ.2, by linarith [hσ.1]⟩
  have hs := Lemma2Replication.massPayoff_support (1 - σ) θ a (a + x)
    hσ' hθ hap (add_nonneg ha hx)
  rw [show 1 - (1 - σ) = σ by ring] at hs
  unfold Lemma2Replication.massMarginal at hs
  rw [show 1 - (1 - σ) = σ by ring, show a + x - a = x by ring] at hs
  have hpow : fringeTarget θ σ cF ^ (1 - σ) ≤ a ^ (1 - σ) :=
    Real.rpow_le_rpow hb.le hcut (sub_nonneg.mpr hσ.2.le)
  rw [fringeTarget_power θ σ cF hθ hσ hc] at hpow
  have hm : σ * θ / a ^ (1 - σ) ≤ cF := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hap _)).2
    have hh := (div_le_iff₀ hc).1 hpow
    linarith
  have hmul := mul_le_mul_of_nonneg_right hm hx
  unfold fringeObjective
  simp only [add_zero, mul_zero, sub_zero]
  linarith

theorem fringePurchase_optimal (θ σ cF a : ℝ)
    (hθ : 0 ≤ θ) (hσ : ValidSigma σ) (hc : 0 < cF) (ha : 0 ≤ a) :
    0 ≤ fringePurchase θ σ cF a ∧
      ∀ x : ℝ, 0 ≤ x → fringeObjective θ σ cF a x ≤
        fringeObjective θ σ cF a (fringePurchase θ σ cF a) := by
  constructor
  · exact le_max_left _ _
  · intro x hx
    by_cases h : a ≤ fringeTarget θ σ cF
    · have he : fringePurchase θ σ cF a = fringeTarget θ σ cF - a :=
        max_eq_right (sub_nonneg.mpr h)
      rw [he]
      unfold fringeObjective
      rw [show a + (fringeTarget θ σ cF - a) = fringeTarget θ σ cF by ring]
      have h' := fringeTarget_maximizes θ σ cF (a + x) hθ hσ hc (add_nonneg ha hx)
      linarith
    · have he : fringePurchase θ σ cF a = 0 :=
        max_eq_left (sub_nonpos.mpr (le_of_not_ge h))
      rw [he]
      exact fringeObjective_noTopUp θ σ cF a x hθ hσ hc ha hx (le_of_not_ge h)

/-- The normalized optimum has the two branches of (31), expressed
first in the transformed mass a. -/
theorem normalizedFringePayoff_mass (θ σ cF a : ℝ)
    (hθ : 0 ≤ θ) (hσ : ValidSigma σ) (hc : 0 < cF) (ha : 0 ≤ a) :
    fringeObjective θ σ cF a (fringePurchase θ σ cF a) -
      outsideOption θ σ cF =
      if a < fringeTarget θ σ cF then cF * a
      else θ * a ^ σ - outsideOption θ σ cF := by
  by_cases h : a < fringeTarget θ σ cF
  · rw [if_pos h]
    have he : fringePurchase θ σ cF a = fringeTarget θ σ cF - a :=
      max_eq_right (sub_nonneg.mpr h.le)
    rw [he]
    unfold fringeObjective
    rw [show a + (fringeTarget θ σ cF - a) = fringeTarget θ σ cF by ring]
    have hv := outsideOption_eq θ σ cF hθ hσ hc
    linarith
  · rw [if_neg h]
    have he : fringePurchase θ σ cF a = 0 :=
      max_eq_left (sub_nonpos.mpr (le_of_not_gt h))
    rw [he]
    simp [fringeObjective]

theorem leaderMass_power (σ δ q : ℝ) (hσ : 0 < σ) (hq : 0 ≤ q) :
    leaderMass σ δ q ^ σ = q ^ δ := by
  unfold leaderMass
  rw [← Real.rpow_mul hq, div_mul_cancel₀ δ (ne_of_gt hσ)]

theorem deterrenceQuantity_mass (θ σ δ cF : ℝ)
    (hθ : 0 ≤ θ) (hσ : ValidSigma σ) (hδ : 0 < δ) (hc : 0 < cF) :
    leaderMass σ δ (deterrenceQuantity θ σ δ cF) = fringeTarget θ σ cF := by
  unfold leaderMass deterrenceQuantity fringeTarget
  rw [← Real.rpow_mul (div_nonneg (mul_nonneg hθ hσ.1.le) hc.le)]
  congr 1
  field_simp [ne_of_gt hσ.1, ne_of_gt hδ, ne_of_gt (sub_pos.mpr hσ.2)]

/-- REP-LEM04: (31) is attained and is the greatest normalized payoff
over the actual nonnegative fringe purchases. -/
theorem lemma4 (θ σ δ cF q : ℝ)
    (hθ : 0 ≤ θ) (hσ : ValidSigma σ) (hδ : 0 < δ) (hc : 0 < cF)
    (hq : 0 ≤ q) :
    IsGreatest {u : ℝ | ∃ x : ℝ, 0 ≤ x ∧
      fringeObjective θ σ cF (leaderMass σ δ q) x - outsideOption θ σ cF = u}
      (normalizedBuyerPayoff θ σ δ cF q) := by
  let a := leaderMass σ δ q
  have ha : 0 ≤ a := Real.rpow_nonneg hq _
  have hhat : 0 ≤ deterrenceQuantity θ σ δ cF :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg hθ hσ.1.le) hc.le) _
  have hiff : a < fringeTarget θ σ cF ↔ q < deterrenceQuantity θ σ δ cF := by
    rw [← deterrenceQuantity_mass θ σ δ cF hθ hσ hδ hc]
    change q ^ (δ / σ) < deterrenceQuantity θ σ δ cF ^ (δ / σ) ↔ _
    exact Real.rpow_lt_rpow_iff hq hhat (div_pos hδ hσ.1)
  have hv := normalizedFringePayoff_mass θ σ cF a hθ hσ hc ha
  have hval : fringeObjective θ σ cF a (fringePurchase θ σ cF a) -
      outsideOption θ σ cF = normalizedBuyerPayoff θ σ δ cF q := by
    rw [hv]
    unfold normalizedBuyerPayoff
    by_cases h : q < deterrenceQuantity θ σ δ cF
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (fun ha' => h (hiff.mp ha'))]
      rw [leaderMass_power σ δ q hσ.1 hq]
  obtain ⟨hn, hm⟩ := fringePurchase_optimal θ σ cF a hθ hσ hc ha
  refine ⟨⟨fringePurchase θ σ cF a, hn, hval⟩, ?_⟩
  intro u hu
  obtain ⟨x, hx, rfl⟩ := hu
  exact (sub_le_sub_right (hm x hx) _).trans_eq hval

end
end Lemma4Replication
end BBS2026

#print axioms BBS2026.Lemma4Replication.fringeTarget_nonneg
#print axioms BBS2026.Lemma4Replication.fringeTarget_power
#print axioms BBS2026.Lemma4Replication.fringeTarget_quality
#print axioms BBS2026.Lemma4Replication.transformedSurplus_eq
#print axioms BBS2026.Lemma4Replication.fringeTarget_maximizes
#print axioms BBS2026.Lemma4Replication.outsideOption_eq
#print axioms BBS2026.Lemma4Replication.fringeObjective_noTopUp
#print axioms BBS2026.Lemma4Replication.fringePurchase_optimal
#print axioms BBS2026.Lemma4Replication.normalizedFringePayoff_mass
#print axioms BBS2026.Lemma4Replication.leaderMass_power
#print axioms BBS2026.Lemma4Replication.deterrenceQuantity_mass
#print axioms BBS2026.Lemma4Replication.lemma4
