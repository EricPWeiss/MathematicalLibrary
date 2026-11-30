import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.FringeThresholdLemmas

/-!
# BBS2026 — REP-PROP07: explicit cutoff equations

Source: arXiv:2502.07736v2, Appendix A, equations (46)–(49).
Write δ = σ + σ̂L. Here cF > 0, cL > 0, 0 < σ < δ < 1.
The strict comparison in (46) applies for positive θ; at θ = 0
both exclusion and the deterrence quantity yield zero.
No assumption of existence of an interior root is made.
-/

namespace BBS2026
namespace Proposition7Replication
noncomputable section

open Lemma4Replication

def entryThreshold (σ δ cF cL : ℝ) : ℝ :=
  (cF / σ) * (cL / cF) ^ ((1 - σ) * δ / (δ - σ))

def switchExponent (σ δ : ℝ) : ℝ :=
  σ * (1 - δ) / ((1 - σ) * δ)

def switchValue (θ σ δ cF cL : ℝ) : ℝ :=
  (cL / δ) * (θ * σ / cF) ^ switchExponent σ δ

theorem switchExponent_range (σ δ : ℝ) (hσ : ValidSigma σ)
    (hδ : ValidSigma δ) (hsδ : σ < δ) :
    0 < switchExponent σ δ ∧ switchExponent σ δ < 1 := by
  have hd : 0 < (1 - σ) * δ := mul_pos (sub_pos.mpr hσ.2) hδ.1
  unfold switchExponent
  exact ⟨div_pos (mul_pos hσ.1 (sub_pos.mpr hδ.2)) hd,
    (div_lt_iff₀ hd).2 (by nlinarith only [hsδ])⟩

theorem deterrence_power (θ σ δ cF : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hδ : ValidSigma δ) (hcF : 0 < cF) :
    deterrenceQuantity θ σ δ cF ^ (1 - δ) =
      (θ * σ / cF) ^ switchExponent σ δ := by
  unfold deterrenceQuantity switchExponent
  rw [← Real.rpow_mul (div_nonneg (mul_nonneg hθ hσ.1.le) hcF.le)]
  congr 1
  ring

/-- Equation (48): the unconstrained monopoly quantity is strictly
above the deterrence boundary iff the virtual type passes the cutoff.
The clipped nonpositive virtual type cannot pass the comparison. -/
theorem monopoly_gt_deterrence_iff (θ h σ δ cF cL : ℝ)
    (hθ : 0 ≤ θ) (hσ : ValidSigma σ) (hδ : ValidSigma δ)
    (hcF : 0 < cF) (hcL : 0 < cL) :
    deterrenceQuantity θ σ δ cF < monopolyQuantity θ h δ cL ↔
      switchValue θ σ δ cF cL < θ - h := by
  have ha : 0 ≤ deterrenceQuantity θ σ δ cF :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg hθ hσ.1.le) hcF.le) _
  have hv : 0 ≤ max 0 (θ - h) := le_max_left _ _
  have hb : 0 ≤ monopolyQuantity θ h δ cL :=
    fringeTarget_nonneg _ δ cL hv hδ hcL
  rw [← Real.rpow_lt_rpow_iff ha hb (sub_pos.mpr hδ.2),
    deterrence_power θ σ δ cF hθ hσ hδ hcF]
  unfold monopolyQuantity
  rw [fringeTarget_power _ δ cL hv hδ hcL]
  have hs : 0 ≤ (θ * σ / cF) ^ switchExponent σ δ :=
    Real.rpow_nonneg (div_nonneg (mul_nonneg hθ hσ.1.le) hcF.le) _
  unfold switchValue
  constructor
  · intro ht
    have hh := (lt_div_iff₀ hcL).1 ht
    have hpos : 0 < max 0 (θ - h) := by
      by_contra hn
      have hz : max 0 (θ - h) = 0 := le_antisymm (le_of_not_gt hn) hv
      rw [hz, zero_mul] at hh
      exact (not_lt_of_ge (mul_nonneg hs hcL.le)) hh
    rw [max_eq_right (by
      rcases le_total (θ - h) 0 with hz | hz
      · rw [max_eq_left hz] at hpos
        exact (lt_irrefl 0 hpos).elim
      · exact hz)] at hh
    rw [show cL / δ * (θ * σ / cF) ^ switchExponent σ δ =
      cL * (θ * σ / cF) ^ switchExponent σ δ / δ by ring]
    exact (div_lt_iff₀ hδ.1).2 (by linarith only [hh])
  · intro ht
    have hh : (θ * σ / cF) ^ switchExponent σ δ * cL < (θ - h) * δ := by
      have hh := (div_lt_iff₀ hδ.1).1 (show cL * (θ * σ / cF) ^
        switchExponent σ δ / δ < θ - h from by
          simpa only [div_mul_eq_mul_div] using ht)
      simpa only [mul_comm] using hh
    apply (lt_div_iff₀ hcL).2
    exact hh.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.1.le)

theorem deterrence_entry_power (θ σ δ cF : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hδ : ValidSigma δ) (hcF : 0 < cF) :
    deterrenceQuantity θ σ δ cF ^ (δ / σ - 1) =
      (θ * σ / cF) ^ ((δ - σ) / ((1 - σ) * δ)) := by
  unfold deterrenceQuantity
  rw [← Real.rpow_mul (div_nonneg (mul_nonneg hθ hσ.1.le) hcF.le)]
  congr 1
  field_simp [ne_of_gt hσ.1, ne_of_gt hδ.1, ne_of_gt (sub_pos.mpr hσ.2)] <;> ring

/-- Equation (46): at positive type the deterrence profit is
strictly positive precisely above the stated entry threshold. -/
theorem deterrenceProfit_pos_iff (θ σ δ cF cL : ℝ)
    (hθ : 0 < θ) (hσ : ValidSigma σ) (hδ : ValidSigma δ)
    (hsδ : σ < δ) (hcF : 0 < cF) (hcL : 0 < cL) :
    0 < lowProfit σ δ cF cL (deterrenceQuantity θ σ δ cF) ↔
      entryThreshold σ δ cF cL < θ := by
  let a := deterrenceQuantity θ σ δ cF
  let e := (δ - σ) / ((1 - σ) * δ)
  have he : 0 < e := div_pos (sub_pos.mpr hsδ) (mul_pos (sub_pos.mpr hσ.2) hδ.1)
  have ha : 0 < a :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hθ hσ.1) hcF) _
  have hpow : a ^ (δ / σ) = a ^ (δ / σ - 1) * a := by
    rw [← Real.rpow_add_one (ne_of_gt ha)]
    congr 1
    ring
  have hfac : lowProfit σ δ cF cL a =
      (cF * (θ * σ / cF) ^ e - cL) * a := by
    unfold lowProfit leaderMass
    rw [hpow, deterrence_entry_power θ σ δ cF hθ.le hσ hδ hcF]
    change cF * ((θ * σ / cF) ^ e * a) - cL * a = _
    ring
  change 0 < lowProfit σ δ cF cL a ↔ _
  rw [hfac, mul_pos_iff_of_pos_right ha, sub_pos]
  have hbase : 0 ≤ cL / cF := div_nonneg hcL.le hcF.le
  have hθbase : 0 ≤ θ * σ / cF := div_nonneg (mul_nonneg hθ.le hσ.1.le) hcF.le
  have hinv : ((cL / cF) ^ (1 / e)) ^ e = cL / cF := by
    rw [← Real.rpow_mul hbase, div_mul_cancel₀ 1 (ne_of_gt he), Real.rpow_one]
  have hentry : entryThreshold σ δ cF cL = cF / σ * (cL / cF) ^ (1 / e) := by
    have heq : 1 / e = (1 - σ) * δ / (δ - σ) := by
      unfold e
      field_simp [ne_of_gt (sub_pos.mpr hsδ), ne_of_gt hδ.1,
        ne_of_gt (sub_pos.mpr hσ.2)] <;> ring
    unfold entryThreshold
    rw [heq]
  rw [hentry]
  constructor
  · intro h
    have hh : cL / cF < (θ * σ / cF) ^ e :=
      (div_lt_iff₀ hcF).2 (by linarith only [h])
    rw [← hinv] at hh
    have hh' := (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hbase _) hθbase he).1 hh
    -- Multiply the target by σ, using the positive input prices.
    have hmul := mul_lt_mul_of_pos_left hh' (div_pos hcF hσ.1)
    have hcancel : cF / σ * (θ * σ / cF) = θ := by
      field_simp [ne_of_gt hcF, ne_of_gt hσ.1]
    rwa [hcancel] at hmul
  · intro h
    have hmul := mul_lt_mul_of_pos_left h (div_pos hσ.1 hcF)
    have hcancel : σ / cF * (cF / σ * (cL / cF) ^ (1 / e)) =
        (cL / cF) ^ (1 / e) := by
      field_simp [ne_of_gt hcF, ne_of_gt hσ.1]
    rw [hcancel] at hmul
    have hh' : (cL / cF) ^ (1 / e) < θ * σ / cF := by
      convert hmul using 1 <;> ring
    have hh := (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hbase _) hθbase he).2 hh'
    rw [hinv] at hh
    have hh'' := (div_lt_iff₀ hcF).1 hh
    linarith only [hh'']

/-- The three candidate quantities are precisely the paper's
exclusion, deterrence and monopoly quantities. This is a pointwise
classification; it is not yet a theorem about global cutoffs. -/
theorem pointwiseQuantity_three_candidates (θ h σ δ cF cL : ℝ) :
    pointwiseQuantity θ h σ δ cF cL = 0 ∨
    pointwiseQuantity θ h σ δ cF cL = deterrenceQuantity θ σ δ cF ∨
    pointwiseQuantity θ h σ δ cF cL = monopolyQuantity θ h δ cL := by
  unfold pointwiseQuantity
  dsimp only
  split
  · exact Or.inl rfl
  · right
    unfold upperCandidate
    rcases le_total (deterrenceQuantity θ σ δ cF) (monopolyQuantity θ h δ cL) with h | h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_left h)

end
end Proposition7Replication
end BBS2026

#print axioms BBS2026.Proposition7Replication.switchExponent_range
#print axioms BBS2026.Proposition7Replication.deterrence_power
#print axioms BBS2026.Proposition7Replication.monopoly_gt_deterrence_iff
#print axioms BBS2026.Proposition7Replication.deterrence_entry_power
#print axioms BBS2026.Proposition7Replication.deterrenceProfit_pos_iff
#print axioms BBS2026.Proposition7Replication.pointwiseQuantity_three_candidates
