import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.ExplicitFringeCutoffLemmas
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.FringeProfitTheorems

/-!
# BBS2026 — REP-PROP07: global three-region structure

Source: arXiv:2502.07736v2, Proposition 7 and Appendix A,
equations (46)–(49). Under nonnegative antitone inverse hazard,
positive optimized virtual profit is an upper set of types.
The strict interior-monopoly condition is also an upper set.
Their infima yield the three regions, including empty regions.

The paper's displayed inequalities overlap at coincident endpoints.
We characterize the open regions and keep the optimizer's explicit
tie selection at the endpoints. This is sufficient for the
atomless expected-profit statement. A pointwise endpoint convention
is recorded separately rather than silently asserted.
-/

open Set

namespace BBS2026
namespace Proposition7Replication
noncomputable section
open Lemma4Replication ScreeningReplication

def Entry (h : ℝ → ℝ) (σ δ cF cL θ : ℝ) : Prop :=
  0 < leaderVirtualProfit θ (h θ) σ δ cF cL
    (upperCandidate θ (h θ) σ δ cF cL)

def Interior (h : ℝ → ℝ) (σ δ cF cL θ : ℝ) : Prop :=
  deterrenceQuantity θ σ δ cF < monopolyQuantity θ (h θ) δ cL

theorem entry_upper (h : ℝ → ℝ) (σ δ cF cL : ℝ)
    (hh : ∀ θ ∈ typeSet, 0 ≤ h θ) (hm : AntitoneOn h typeSet)
    (hσ : ValidSigma σ) (hδ : ValidSigma δ) (hsδ : σ ≤ δ)
    (hcF : 0 < cF) (hcL : 0 < cL)
    (x y : ℝ) (hx : x ∈ typeSet) (hy : y ∈ typeSet) (hxy : x ≤ y)
    (he : Entry h σ δ cF cL x) :
    Entry h σ δ cF cL y := by
  let a := upperCandidate x (h x) σ δ cF cL
  have ha : 0 ≤ a := (show 0 ≤ deterrenceQuantity x σ δ cF from
    Real.rpow_nonneg (div_nonneg (mul_nonneg hx.1 hσ.1.le) hcF.le) _).trans
      (le_max_left _ _)
  have hp : 0 < leaderVirtualProfit y (h y) σ δ cF cL a :=
    he.trans_le (leaderVirtualProfit_type_mono x y (h x) (h y) σ δ cF cL
      a hx.1 hxy (hh y hy) (hm hx hy hxy) hσ hδ.1 hcF ha)
  by_contra hn
  have hno : leaderVirtualProfit y (h y) σ δ cF cL
      (upperCandidate y (h y) σ δ cF cL) ≤ 0 := le_of_not_gt hn
  have hq : pointwiseQuantity y (h y) σ δ cF cL = 0 := if_pos hno
  have ho := (pointwiseQuantity_optimal y (h y) σ δ cF cL
    hy.1 hσ hδ hsδ hcF hcL).2 a ha
  rw [hq, leaderVirtualProfit_zero y (h y) σ δ cF cL hy.1 hσ hδ.1 hcF] at ho
  exact (not_lt_of_ge ho) hp

theorem switchValue_factor (θ σ δ cF cL : ℝ) (hθ : 0 ≤ θ)
    (hσ : ValidSigma σ) (hcF : 0 < cF) :
    switchValue θ σ δ cF cL =
      ((cL / δ) * (σ / cF) ^ switchExponent σ δ) *
        θ ^ switchExponent σ δ := by
  unfold switchValue
  rw [show θ * σ / cF = θ * (σ / cF) by ring,
    Real.mul_rpow hθ (div_nonneg hσ.1.le hcF.le)]
  ring

theorem interior_upper (h : ℝ → ℝ) (σ δ cF cL : ℝ)
    (hh : ∀ θ ∈ typeSet, 0 ≤ h θ) (hm : AntitoneOn h typeSet)
    (hσ : ValidSigma σ) (hδ : ValidSigma δ) (hsδ : σ < δ)
    (hcF : 0 < cF) (hcL : 0 < cL)
    (x y : ℝ) (hx : x ∈ typeSet) (hy : y ∈ typeSet) (hxy : x ≤ y)
    (hi : Interior h σ δ cF cL x) :
    Interior h σ δ cF cL y := by
  have hcross := (monopoly_gt_deterrence_iff x (h x) σ δ cF cL
    hx.1 hσ hδ hcF hcL).1 hi
  have hk : 0 ≤ (cL / δ) * (σ / cF) ^ switchExponent σ δ :=
    mul_nonneg (div_nonneg hcL.le hδ.1.le)
      (Real.rpow_nonneg (div_nonneg hσ.1.le hcF.le) _)
  rw [switchValue_factor x σ δ cF cL hx.1 hσ hcF] at hcross
  have hxpos : 0 < x := by
    have hnonneg : 0 ≤ ((cL / δ) * (σ / cF) ^ switchExponent σ δ) *
        x ^ switchExponent σ δ := mul_nonneg hk (Real.rpow_nonneg hx.1 _)
    linarith only [hnonneg, hcross, hh x hx]
  have hnew := mhr_sublinear_crossing x y (h x) (h y)
    ((cL / δ) * (σ / cF) ^ switchExponent σ δ) (switchExponent σ δ)
    hxy hxpos (hh x hx) (hm hx hy hxy) hk
    (switchExponent_range σ δ hσ hδ hsδ).2.le hcross
  rw [← switchValue_factor y σ δ cF cL hy.1 hσ hcF] at hnew
  exact (monopoly_gt_deterrence_iff y (h y) σ δ cF cL
    hy.1 hσ hδ hcF hcL).2 hnew

/-- An upper set of types has a cutoff; the sentinel 2 permits an
empty upper set on [0,1]. No continuity of the hazard rate is needed. -/
theorem upperSet_cutoff (P : ℝ → Prop)
    (hP : ∀ x y, x ∈ typeSet → y ∈ typeSet → x ≤ y → P x → P y) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 ∧
      (∀ θ ∈ typeSet, θ < a → ¬ P θ) ∧
      (∀ θ ∈ typeSet, a < θ → P θ) := by
  let S : Set ℝ := {θ | θ ∈ typeSet ∧ P θ} ∪ {2}
  have hne : S.Nonempty := ⟨2, Or.inr rfl⟩
  have hnonneg : ∀ x ∈ S, 0 ≤ x := by
    intro x hx
    rcases hx with hx | hx
    · exact hx.1.1
    · have he : x = 2 := hx
      rw [he]
      norm_num
  have hbb : BddBelow S := ⟨0, hnonneg⟩
  refine ⟨sInf S, le_csInf hne hnonneg, ?_, ?_, ?_⟩
  · exact csInf_le hbb (Or.inr rfl)
  · intro θ hθ ht hp
    exact (not_le_of_gt ht) (csInf_le hbb (Or.inl ⟨hθ, hp⟩))
  · intro θ hθ ht
    by_contra hn
    have hl : θ ≤ sInf S := by
      apply le_csInf hne
      intro x hx
      rcases hx with hx | hx
      · by_contra! hlt
        exact hn (hP x θ hx.1 hθ hlt.le hx.2)
      · have he : x = 2 := hx
        rw [he]
        linarith [hθ.2]
    exact (not_le_of_gt ht) hl

theorem pointwiseQuantity_excluded (h : ℝ → ℝ) (σ δ cF cL θ : ℝ)
    (hn : ¬ Entry h σ δ cF cL θ) :
    pointwiseQuantity θ (h θ) σ δ cF cL = 0 :=
  if_pos (le_of_not_gt hn)

theorem pointwiseQuantity_deterrence (h : ℝ → ℝ) (σ δ cF cL θ : ℝ)
    (he : Entry h σ δ cF cL θ) (hi : ¬ Interior h σ δ cF cL θ) :
    pointwiseQuantity θ (h θ) σ δ cF cL = deterrenceQuantity θ σ δ cF := by
  have hq : pointwiseQuantity θ (h θ) σ δ cF cL =
      upperCandidate θ (h θ) σ δ cF cL := if_neg (not_le_of_gt he)
  rw [hq]
  exact max_eq_left (le_of_not_gt hi)

theorem pointwiseQuantity_monopoly (h : ℝ → ℝ) (σ δ cF cL θ : ℝ)
    (he : Entry h σ δ cF cL θ) (hi : Interior h σ δ cF cL θ) :
    pointwiseQuantity θ (h θ) σ δ cF cL = monopolyQuantity θ (h θ) δ cL := by
  have hq : pointwiseQuantity θ (h θ) σ δ cF cL =
      upperCandidate θ (h θ) σ δ cF cL := if_neg (not_le_of_gt he)
  rw [hq]
  exact max_eq_right (le_of_lt hi)

/-- REP-PROP07 open-region characterization. At either cutoff use
the pointwise optimizer itself; changing a singleton does not
affect the atomless expected-profit comparison. -/
theorem proposition7_three_regions (h : ℝ → ℝ) (σ δ cF cL : ℝ)
    (hh : ∀ θ ∈ typeSet, 0 ≤ h θ) (hm : AntitoneOn h typeSet)
    (hσ : ValidSigma σ) (hδ : ValidSigma δ) (hsδ : σ < δ)
    (hcF : 0 < cF) (hcL : 0 < cL) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 2 ∧
      (∀ θ ∈ typeSet, θ < a →
        pointwiseQuantity θ (h θ) σ δ cF cL = 0) ∧
      (∀ θ ∈ typeSet, a < θ → θ < b →
        pointwiseQuantity θ (h θ) σ δ cF cL = deterrenceQuantity θ σ δ cF) ∧
      (∀ θ ∈ typeSet, b < θ →
        pointwiseQuantity θ (h θ) σ δ cF cL = monopolyQuantity θ (h θ) δ cL) := by
  obtain ⟨a, ha0, ha2, hano, hayes⟩ := upperSet_cutoff (Entry h σ δ cF cL)
    (entry_upper h σ δ cF cL hh hm hσ hδ hsδ.le hcF hcL)
  obtain ⟨s, hs0, hs2, hsno, hsyes⟩ := upperSet_cutoff (Interior h σ δ cF cL)
    (interior_upper h σ δ cF cL hh hm hσ hδ hsδ hcF hcL)
  refine ⟨a, max a s, ha0, le_max_left _ _, max_le ha2 hs2, ?_, ?_, ?_⟩
  · intro θ hθ hlt
    exact pointwiseQuantity_excluded h σ δ cF cL θ (hano θ hθ hlt)
  · intro θ hθ hlt hlt'
    have hts : θ < s := by
      rcases le_total a s with h | h
      · rwa [max_eq_right h] at hlt'
      · rw [max_eq_left h] at hlt'
        exact (lt_asymm hlt hlt').elim
    exact pointwiseQuantity_deterrence h σ δ cF cL θ
      (hayes θ hθ hlt) (hsno θ hθ hts)
  · intro θ hθ hlt
    exact pointwiseQuantity_monopoly h σ δ cF cL θ
      (hayes θ hθ ((le_max_left _ _).trans_lt hlt))
      (hsyes θ hθ ((le_max_right _ _).trans_lt hlt))

end
end Proposition7Replication
end BBS2026

#print axioms BBS2026.Proposition7Replication.entry_upper
#print axioms BBS2026.Proposition7Replication.switchValue_factor
#print axioms BBS2026.Proposition7Replication.interior_upper
#print axioms BBS2026.Proposition7Replication.upperSet_cutoff
#print axioms BBS2026.Proposition7Replication.pointwiseQuantity_excluded
#print axioms BBS2026.Proposition7Replication.pointwiseQuantity_deterrence
#print axioms BBS2026.Proposition7Replication.pointwiseQuantity_monopoly
#print axioms BBS2026.Proposition7Replication.proposition7_three_regions
