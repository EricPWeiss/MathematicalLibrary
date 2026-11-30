import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.MultiModelPartitionLemmas

/-!
# BBS2026 — REP-LEM02, step 3: Boundary cases and final payoff formula

Source: arXiv:2502.07736v2, Section 5, equations (18)–(20), and
Appendix A, pp. 36–37. The text omits zero-quality models from the
positive-quality computation. We explicitly implement their omission:
they contribute zero payoff and need not receive any positive mass.
We also handle a zero aggregate buyer type and the all-zero quality case.

This file stays within the common-exponent statement of Lemma 2.
It is not a heterogeneous-exponent generalization.
-/

open MeasureTheory
open scoped BigOperators

namespace BBS2026
namespace Lemma2Replication
noncomputable section

/-- REP-LEM02-B01: The quality moment is nonnegative. -/
theorem qualityMoment_nonneg {L : ℕ} (σ : ℝ) (Q : Fin L → ℝ)
    (hQ : ∀ l, 0 ≤ Q l) : 0 ≤ qualityMoment σ Q := by
  unfold qualityMoment
  exact Finset.sum_nonneg (fun l _ => Real.rpow_nonneg (hQ l) _)

/-- REP-LEM02-B02: One positive quality makes the quality moment positive. -/
theorem qualityMoment_pos_of_exists {L : ℕ} (σ : ℝ) (Q : Fin L → ℝ)
    (hQ : ∀ l, 0 ≤ Q l) (hpos : ∃ l, 0 < Q l) :
    0 < qualityMoment σ Q := by
  obtain ⟨l, hl⟩ := hpos
  unfold qualityMoment
  exact (Real.rpow_pos_of_pos hl (1 / σ)).trans_le
    (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hQ j) _) (Finset.mem_univ l))

/-- REP-LEM02-B03: A nonnegative vector with zero sum has zero coordinates. -/
theorem mass_eq_zero_of_sum_zero {L : ℕ} (a : Fin L → ℝ)
    (ha : ∀ l, 0 ≤ a l) (hs : (∑ l, a l) = 0) : ∀ l, a l = 0 := by
  intro l
  have h : a l ≤ ∑ j, a j :=
    Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ l)
  rw [hs] at h
  exact le_antisymm h (ha l)

/-- REP-LEM02-B04: The same FOC solution works with zero-quality models
omitted. For zero Q_l, the candidate assigns zero mass and the global
support inequality reduces to nonnegativity of the common multiplier. -/
theorem massSolution_nonnegativeQuality {L : ℕ}
    (σ M : ℝ) (Q : Fin L → ℝ)
    (hσ : ValidSigma σ) (hM : 0 < M) (hQ : ∀ l, 0 ≤ Q l)
    (hS : 0 < qualityMoment σ Q) :
    let a := optimalTaskMass σ M Q
    (∀ l, 0 ≤ a l) ∧ (∑ l, a l) = M ∧
      massPayoff σ Q a = M ^ (1 - σ) * qualityMoment σ Q ^ σ ∧
      ∀ b : Fin L → ℝ, (∀ l, 0 ≤ b l) → (∑ l, b l) = M →
        massPayoff σ Q b ≤ massPayoff σ Q a := by
  dsimp only
  let S := qualityMoment σ Q
  let a := optimalTaskMass σ M Q
  have hr : 0 < M / S := div_pos hM hS
  have hd : 0 < (M / S) ^ σ := Real.rpow_pos_of_pos hr _
  have hp : 0 < 1 / σ := one_div_pos.mpr hσ.1
  have ha : ∀ l, 0 ≤ a l := by
    intro l
    exact mul_nonneg hr.le (Real.rpow_nonneg (hQ l) _)
  have haSum : (∑ l, a l) = M := by
    unfold a optimalTaskMass
    rw [← Finset.mul_sum]
    change M / S * S = M
    exact div_mul_cancel₀ M (ne_of_gt hS)
  have haZero (l : Fin L) (hl : Q l = 0) : a l = 0 := by
    unfold a optimalTaskMass
    rw [hl, Real.zero_rpow (ne_of_gt hp), mul_zero]
  have haPos (l : Fin L) (hl : 0 < Q l) : 0 < a l :=
    mul_pos hr (Real.rpow_pos_of_pos hl _)
  have hpower (l : Fin L) : a l ^ σ = (M / S) ^ σ * Q l := by
    unfold a optimalTaskMass
    rw [Real.mul_rpow hr.le (Real.rpow_nonneg (hQ l) _),
      ← Real.rpow_mul (hQ l),
      show (1 / σ) * σ = 1 by exact div_mul_cancel₀ 1 (ne_of_gt hσ.1),
      Real.rpow_one]
  have hterm (l : Fin L) : Q l * a l ^ (1 - σ) = a l / (M / S) ^ σ := by
    rcases eq_or_lt_of_le (hQ l) with hl | hl
    · have hzero := hl.symm
      rw [hzero, haZero l hzero, zero_mul, zero_div]
    · rw [← Real.rpow_one_sub' (haPos l hl).le
        (ne_of_gt (sub_pos.mpr hσ.2)), hpower l]
      field_simp [ne_of_gt hd, ne_of_gt hl] <;> ring
  refine ⟨ha, haSum, ?_, ?_⟩
  · change massPayoff σ Q a = M ^ (1 - σ) * S ^ σ
    unfold massPayoff
    calc
      (∑ l, Q l * a l ^ (1 - σ)) = ∑ l, a l / (M / S) ^ σ :=
        Finset.sum_congr rfl (fun l _ => hterm l)
      _ = M / (M / S) ^ σ := by rw [← Finset.sum_div, haSum]
      _ = M ^ (1 - σ) * S ^ σ := by
        rw [Real.div_rpow hM.le hS.le,
          ← Real.rpow_one_sub' hM.le (ne_of_gt (sub_pos.mpr hσ.2))]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hM σ),
          ne_of_gt (Real.rpow_pos_of_pos hS σ)] <;> ring
  · intro b hb hbSum
    let k := (1 - σ) / (M / S) ^ σ
    have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hσ.2.le) hd.le
    have hbound (l : Fin L) :
        Q l * b l ^ (1 - σ) ≤ Q l * a l ^ (1 - σ) + k * (b l - a l) := by
      rcases eq_or_lt_of_le (hQ l) with hl | hl
      · have hz := hl.symm
        rw [hz, haZero l hz, zero_mul, zero_mul, zero_add, sub_zero]
        exact mul_nonneg hk (hb l)
      · have hm : massMarginal σ (Q l) (a l) = k := by
          unfold massMarginal k
          rw [hpower l]
          field_simp [ne_of_gt hd, ne_of_gt hl]
        have h := massPayoff_support σ (Q l) (a l) (b l)
          hσ hl.le (haPos l hl) (hb l)
        rwa [hm] at h
    have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hbound l)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hbSum, haSum, sub_self, mul_zero, add_zero] at hsum
    exact hsum

/-- REP-LEM02-B05: A measurable task partition exists even in degenerate
cases, where the buyer is indifferent to the allocation. -/
theorem partition_exists {L : ℕ} (w : BuyerType) (σ : ℝ)
    (hσ : ValidSigma σ) (hw : MeasurableBuyer w) (hL : 0 < L) :
    ∃ I : Fin L → Set ℝ, IsTaskPartition 0 1 I := by
  classical
  let j : Fin L := ⟨0, hL⟩
  let a : Fin L → ℝ := fun l => if l = j then typeMoment w σ else 0
  have ha : ∀ l, 0 ≤ a l := by
    intro l
    dsimp [a]
    split <;> simp [typeMoment_nonneg]
  have hsum : (∑ l, a l) = typeMoment w σ := by simp [a]
  obtain ⟨I, hI, _, _, _⟩ := exists_partition_of_masses w σ hσ hw hL a ha hsum
  exact ⟨I, hI⟩

/-- REP-LEM02-B06: All partition payoffs vanish for a zero aggregate type. -/
theorem partitionPayoff_zeroMoment {L : ℕ} (w : BuyerType) (σ : ℝ)
    (hσ : ValidSigma σ) (hw : MeasurableBuyer w) (Q : Fin L → ℝ)
    (I : Fin L → Set ℝ) (hI : IsTaskPartition 0 1 I)
    (hM : typeMoment w σ = 0) : partitionPayoff w σ Q I = 0 := by
  have hs := partitionMass_sum w σ hσ hw I hI
  rw [hM] at hs
  have hz := mass_eq_zero_of_sum_zero (fun l => partitionMass w σ (I l))
    (fun l => partitionMass_nonneg w σ (I l)) hs
  unfold partitionPayoff massPayoff
  apply Finset.sum_eq_zero
  intro l _
  change Q l * partitionMass w σ (I l) ^ (1 - σ) = 0
  rw [show partitionMass w σ (I l) = 0 from hz l,
    Real.zero_rpow (ne_of_gt (sub_pos.mpr hσ.2)), mul_zero]

/-- REP-LEM02-B07: The published payoff is the greatest attainable
partition payoff, including the zero-quality and zero-type cases. -/
theorem lemma2_isGreatest {L : ℕ} (w : BuyerType) (σ : ℝ)
    (hσ : ValidSigma σ) (hw : MeasurableBuyer w) (hL : 0 < L)
    (Q : Fin L → ℝ) (hQ : ∀ l, 0 ≤ Q l) :
    IsGreatest (attainablePartitionPayoffs w σ Q)
      (aggregateType w σ * qualityMoment σ Q ^ σ) := by
  classical
  by_cases hM0 : typeMoment w σ = 0
  · have htarget : aggregateType w σ * qualityMoment σ Q ^ σ = 0 := by
      unfold aggregateType
      change typeMoment w σ ^ (1 - σ) * qualityMoment σ Q ^ σ = 0
      rw [hM0, Real.zero_rpow (ne_of_gt (sub_pos.mpr hσ.2)), zero_mul]
    rw [htarget]
    obtain ⟨I, hI⟩ := partition_exists w σ hσ hw hL
    refine ⟨⟨I, hI, partitionPayoff_zeroMoment w σ hσ hw Q I hI hM0⟩, ?_⟩
    intro p hp
    obtain ⟨J, hJ, rfl⟩ := hp
    exact (partitionPayoff_zeroMoment w σ hσ hw Q J hJ hM0).le
  by_cases hS0 : qualityMoment σ Q = 0
  · have hQzero : ∀ l, Q l = 0 := by
      intro l
      by_contra hn
      have hp := qualityMoment_pos_of_exists σ Q hQ
        ⟨l, lt_of_le_of_ne (hQ l) (Ne.symm hn)⟩
      rw [hS0] at hp
      exact (lt_irrefl 0) hp
    have hzero (I : Fin L → Set ℝ) : partitionPayoff w σ Q I = 0 := by
      unfold partitionPayoff massPayoff
      apply Finset.sum_eq_zero
      intro l _
      rw [hQzero l, zero_mul]
    rw [hS0, Real.zero_rpow (ne_of_gt hσ.1), mul_zero]
    obtain ⟨I, hI⟩ := partition_exists w σ hσ hw hL
    refine ⟨⟨I, hI, hzero I⟩, ?_⟩
    intro p hp
    obtain ⟨J, hJ, rfl⟩ := hp
    exact (hzero J).le
  have hM : 0 < typeMoment w σ :=
    lt_of_le_of_ne (typeMoment_nonneg w σ) (Ne.symm hM0)
  have hS : 0 < qualityMoment σ Q :=
    lt_of_le_of_ne (qualityMoment_nonneg σ Q hQ) (Ne.symm hS0)
  let a := optimalTaskMass σ (typeMoment w σ) Q
  obtain ⟨ha, hsum, hval, hmax⟩ :=
    massSolution_nonnegativeQuality σ (typeMoment w σ) Q hσ hM hQ hS
  obtain ⟨I, hI, _, _, hmass⟩ := exists_partition_of_masses w σ hσ hw hL a ha hsum
  have heq : (fun l => partitionMass w σ (I l)) = a := funext hmass
  constructor
  · refine ⟨I, hI, ?_⟩
    unfold partitionPayoff
    rw [heq]
    exact hval
  · intro p hp
    obtain ⟨J, hJ, rfl⟩ := hp
    exact (hmax _ (fun l => partitionMass_nonneg w σ (J l))
      (partitionMass_sum w σ hσ hw J hJ)).trans_eq hval

/-- BBS2026-LEM02: Buyer-optimal payoff, equation (20).
Here multiModelPayoff is defined from the paper's conditional
partition values (18)–(19), and the preceding proof supplies attainment. -/
theorem lemma2 {L : ℕ} (w : BuyerType) (σ : ℝ)
    (hσ : ValidSigma σ) (hw : MeasurableBuyer w) (hL : 0 < L)
    (Q : Fin L → ℝ) (hQ : ∀ l, 0 ≤ Q l) :
    multiModelPayoff w σ Q = aggregateType w σ * (∑ l, Q l ^ (1 / σ)) ^ σ := by
  unfold multiModelPayoff
  exact (lemma2_isGreatest w σ hσ hw hL Q hQ).csSup_eq

end
end Lemma2Replication
end BBS2026

#print axioms BBS2026.Lemma2Replication.qualityMoment_nonneg
#print axioms BBS2026.Lemma2Replication.qualityMoment_pos_of_exists
#print axioms BBS2026.Lemma2Replication.mass_eq_zero_of_sum_zero
#print axioms BBS2026.Lemma2Replication.massSolution_nonnegativeQuality
#print axioms BBS2026.Lemma2Replication.partition_exists
#print axioms BBS2026.Lemma2Replication.partitionPayoff_zeroMoment
#print axioms BBS2026.Lemma2Replication.lemma2_isGreatest
#print axioms BBS2026.Lemma2Replication.lemma2
