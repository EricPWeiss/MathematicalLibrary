import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Propositions
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# BBS2026 — REP-LEM02, step 1: Marginal gains and optimal task masses

Source: Bergemann, Bonatti and Smolin, *Menu Pricing of Large Language
Models*, arXiv:2502.07736v2 (2026), Section 5, equations (18)–(20),
Appendix A, pp. 36–37, equations (41)–(42) and the displayed
common-exponent solution.

For the common inference degree σ, put
  M = ∫ w(i)^(1/(1-σ)) di,
  a_l = ∫_{I_l} w(i)^(1/(1-σ)) di,
  S = ∑ Q_l^(1/σ).
The paper equalizes the marginal gains across active models and obtains
  a_l = M * Q_l^(1/σ) / S.
We verify this first-order condition and its global sufficiency using
the supporting-line inequality for the concave scalar payoff. We then
evaluate the candidate payoff. This is the scalar part of the authors'
partition argument, not an alternative proof by Hölder's inequality.

As in the paper, the positive case takes Q_l > 0 (zero-quality models
are omitted). The existence of a measurable task partition with these
masses, the reduction from actual task partitions, and degenerate cases
must still be established in the subsequent module. In particular,
this file alone does not establish Lemma 2 for the original task space.
-/

open scoped BigOperators

namespace BBS2026
namespace Lemma2Replication
noncomputable section

/-- REP-LEM02-D01: The transformed valuation mass summed over models. -/
def qualityMoment {L : ℕ} (σ : ℝ) (Q : Fin L → ℝ) : ℝ :=
  ∑ l, Q l ^ (1 / σ)

/-- REP-LEM02-D02: The optimal model-specific mass in Appendix A.
The factor M / S is written first for the subsequent power calculation. -/
def optimalTaskMass {L : ℕ} (σ M : ℝ) (Q : Fin L → ℝ) (l : Fin L) : ℝ :=
  (M / qualityMoment σ Q) * Q l ^ (1 / σ)

/-- REP-LEM02-D03: Equation (19), expressed in terms of partition masses. -/
def massPayoff {L : ℕ} (σ : ℝ) (Q a : Fin L → ℝ) : ℝ :=
  ∑ l, Q l * a l ^ (1 - σ)

/-- REP-LEM02-D04: The marginal gain per unit of transformed mass.
Multiplying this by w(i)^(1/(1-σ)) gives equation (41). -/
def massMarginal (σ Q a : ℝ) : ℝ :=
  (1 - σ) * Q / a ^ σ

/-- REP-LEM02-M01: Differentiate the model-specific payoff in (18)
with respect to its positive transformed valuation mass. -/
theorem massPayoff_hasDerivAt (σ Q a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun m : ℝ => Q * m ^ (1 - σ)) (massMarginal σ Q a) a := by
  have hd := (Real.hasDerivAt_rpow_const (p := 1 - σ)
    (Or.inl (ne_of_gt ha))).const_mul Q
  have heq : Q * ((1 - σ) * a ^ ((1 - σ) - 1)) =
      massMarginal σ Q a := by
    unfold massMarginal
    rw [show (1 - σ) - 1 = -σ by ring, Real.rpow_neg ha.le]
    ring
  exact heq ▸ hd

/-- REP-LEM02-M02: Equation (41), for a positive mass and any task value.
This is the derivative with respect to the amount of a task added. -/
theorem taskMarginal_hasDerivAt (σ Q a w : ℝ) (ha : 0 < a) :
    HasDerivAt
      (fun t : ℝ => Q * (a + t * w ^ aggregationExponent σ) ^ (1 - σ))
      (massMarginal σ Q a * w ^ aggregationExponent σ) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => a + t * w ^ aggregationExponent σ)
      (w ^ aggregationExponent σ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (w ^ aggregationExponent σ)).const_add a
  have hout : HasDerivAt (fun m : ℝ => Q * m ^ (1 - σ))
      (massMarginal σ Q a) (a + (0 : ℝ) * w ^ aggregationExponent σ) := by
    simpa only [zero_mul, add_zero] using massPayoff_hasDerivAt σ Q a ha
  have hpow := hout.comp 0 hlin
  simpa only [Function.comp_def] using hpow

/-- REP-LEM02-M03: The aggregate quality moment is positive. -/
theorem qualityMoment_pos {L : ℕ} (σ : ℝ) (Q : Fin L → ℝ)
    (hL : 0 < L) (hQ : ∀ l, 0 < Q l) : 0 < qualityMoment σ Q := by
  unfold qualityMoment
  exact Finset.sum_pos (fun l _ => Real.rpow_pos_of_pos (hQ l) _)
    ⟨⟨0, hL⟩, Finset.mem_univ _⟩

/-- REP-LEM02-M04: Every active model receives positive mass. -/
theorem optimalTaskMass_pos {L : ℕ} (σ M : ℝ) (Q : Fin L → ℝ)
    (hL : 0 < L) (hM : 0 < M) (hQ : ∀ l, 0 < Q l) (l : Fin L) :
    0 < optimalTaskMass σ M Q l := by
  unfold optimalTaskMass
  exact mul_pos (div_pos hM (qualityMoment_pos σ Q hL hQ))
    (Real.rpow_pos_of_pos (hQ l) _)

/-- REP-LEM02-M05: The authors' mass formula exhausts the task moment. -/
theorem optimalTaskMass_sum {L : ℕ} (σ M : ℝ) (Q : Fin L → ℝ)
    (hL : 0 < L) (hQ : ∀ l, 0 < Q l) :
    (∑ l, optimalTaskMass σ M Q l) = M := by
  unfold optimalTaskMass
  rw [← Finset.mul_sum]
  change M / qualityMoment σ Q * qualityMoment σ Q = M
  exact div_mul_cancel₀ M (ne_of_gt (qualityMoment_pos σ Q hL hQ))

/-- REP-LEM02-M06: The common-exponent mass ratio in (42). -/
theorem optimalTaskMass_power {L : ℕ} (σ M : ℝ) (Q : Fin L → ℝ)
    (hs : 0 < σ) (hL : 0 < L) (hM : 0 < M)
    (hQ : ∀ l, 0 < Q l) (l : Fin L) :
    optimalTaskMass σ M Q l ^ σ =
      (M / qualityMoment σ Q) ^ σ * Q l := by
  have hr : 0 < M / qualityMoment σ Q := div_pos hM (qualityMoment_pos σ Q hL hQ)
  unfold optimalTaskMass
  rw [Real.mul_rpow hr.le (Real.rpow_nonneg (hQ l).le _),
    ← Real.rpow_mul (hQ l).le,
    show (1 / σ) * σ = 1 by exact div_mul_cancel₀ 1 (ne_of_gt hs),
    Real.rpow_one]

/-- REP-LEM02-M07: The displayed candidate satisfies the equalized
marginal-gain condition (42) for common σ. -/
theorem optimalTaskMass_marginal {L : ℕ} (σ M : ℝ) (Q : Fin L → ℝ)
    (hs : 0 < σ) (hL : 0 < L) (hM : 0 < M)
    (hQ : ∀ l, 0 < Q l) (l : Fin L) :
    massMarginal σ (Q l) (optimalTaskMass σ M Q l) =
      (1 - σ) / (M / qualityMoment σ Q) ^ σ := by
  have hr : 0 < (M / qualityMoment σ Q) ^ σ :=
    Real.rpow_pos_of_pos (div_pos hM (qualityMoment_pos σ Q hL hQ)) _
  unfold massMarginal
  rw [optimalTaskMass_power σ M Q hs hL hM hQ l]
  field_simp [ne_of_gt hr, ne_of_gt (hQ l)] <;> ring

/-- REP-LEM02-M08: The formula is implied by the common marginal ratio
and the mass constraint, rather than chosen independently of (42). -/
theorem taskMass_eq_of_commonRatio {L : ℕ} (σ M r : ℝ)
    (Q a : Fin L → ℝ) (hs : 0 < σ) (hr : 0 < r)
    (hL : 0 < L) (hQ : ∀ l, 0 < Q l) (ha : ∀ l, 0 < a l)
    (hSum : (∑ l, a l) = M)
    (hRatio : ∀ l, a l ^ σ = r * Q l) :
    ∀ l, a l = optimalTaskMass σ M Q l := by
  have hp : ∀ l, a l = r ^ (1 / σ) * Q l ^ (1 / σ) := by
    intro l
    calc
      a l = (a l ^ σ) ^ (1 / σ) := by
        rw [← Real.rpow_mul (ha l).le,
          show σ * (1 / σ) = 1 by field_simp [ne_of_gt hs],
          Real.rpow_one]
      _ = _ := by rw [hRatio l, Real.mul_rpow hr.le (hQ l).le]
  have htotal : r ^ (1 / σ) * qualityMoment σ Q = M := by
    rw [← hSum, qualityMoment, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => (hp l).symm)
  have heq : r ^ (1 / σ) = M / qualityMoment σ Q :=
    (eq_div_iff (ne_of_gt (qualityMoment_pos σ Q hL hQ))).2 htotal
  intro l
  simpa only [optimalTaskMass, heq] using hp l

/-- REP-LEM02-M09: Concavity supplies the omitted sufficiency step.
At a positive mass a, the tangent majorizes the payoff at any b ≥ 0. -/
theorem massPayoff_support (σ Q a b : ℝ) (hσ : ValidSigma σ)
    (hQ : 0 ≤ Q) (ha : 0 < a) (hb : 0 ≤ b) :
    Q * b ^ (1 - σ) ≤ Q * a ^ (1 - σ) +
      massMarginal σ Q a * (b - a) := by
  have hdiv : 0 ≤ b / a := div_nonneg hb ha.le
  have hshift : -1 ≤ b / a - 1 := by linarith
  have hp : 0 ≤ 1 - σ := sub_nonneg.mpr hσ.2.le
  have hp1 : 1 - σ ≤ 1 := by linarith [hσ.1]
  have hbern := rpow_one_add_le_one_add_mul_self hshift hp hp1
  have hratio : (b / a) ^ (1 - σ) ≤ 1 + (1 - σ) * (b / a - 1) := by
    simpa [show 1 + (b / a - 1) = b / a by ring, mul_comm] using hbern
  have hpow : 0 < a ^ (1 - σ) := Real.rpow_pos_of_pos ha _
  have hden : 0 < a ^ σ := Real.rpow_pos_of_pos ha _
  rw [Real.div_rpow hb ha.le] at hratio
  have hbnd := (div_le_iff₀ hpow).mp hratio
  have hscaled := mul_le_mul_of_nonneg_left hbnd hQ
  have heq : Q * ((1 + (1 - σ) * (b / a - 1)) * a ^ (1 - σ)) =
      Q * a ^ (1 - σ) + massMarginal σ Q a * (b - a) := by
    rw [Real.rpow_one_sub' ha.le (ne_of_gt (sub_pos.mpr hσ.2))]
    unfold massMarginal
    field_simp [ne_of_gt ha, ne_of_gt hden] <;> ring
  exact hscaled.trans_eq heq

/-- REP-LEM02-M10: The equalized marginal gains certify the global
maximum over feasible masses, including zero components of rivals. -/
theorem optimalTaskMass_maximizes {L : ℕ} (σ M : ℝ) (Q b : Fin L → ℝ)
    (hσ : ValidSigma σ) (hL : 0 < L) (hM : 0 < M)
    (hQ : ∀ l, 0 < Q l) (hb : ∀ l, 0 ≤ b l)
    (hbSum : (∑ l, b l) = M) :
    massPayoff σ Q b ≤ massPayoff σ Q (optimalTaskMass σ M Q) := by
  let k := (1 - σ) / (M / qualityMoment σ Q) ^ σ
  have hbound (l : Fin L) :
      Q l * b l ^ (1 - σ) ≤ Q l * optimalTaskMass σ M Q l ^ (1 - σ) +
        k * (b l - optimalTaskMass σ M Q l) := by
    have h := massPayoff_support σ (Q l) (optimalTaskMass σ M Q l) (b l)
      hσ (hQ l).le (optimalTaskMass_pos σ M Q hL hM hQ l) (hb l)
    rw [optimalTaskMass_marginal σ M Q hσ.1 hL hM hQ l] at h
    exact h
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hbound l)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hbSum, optimalTaskMass_sum σ M Q hL hQ, sub_self, mul_zero, add_zero] at hsum
  exact hsum

/-- REP-LEM02-M11: Substitute the authors' mass formula to recover
the exact payoff expression (20), at the scalar optimum. -/
theorem optimalTaskMass_payoff {L : ℕ} (σ M : ℝ) (Q : Fin L → ℝ)
    (hσ : ValidSigma σ) (hL : 0 < L) (hM : 0 < M)
    (hQ : ∀ l, 0 < Q l) :
    massPayoff σ Q (optimalTaskMass σ M Q) =
      M ^ (1 - σ) * qualityMoment σ Q ^ σ := by
  let S := qualityMoment σ Q
  have hS : 0 < S := qualityMoment_pos σ Q hL hQ
  have hr : 0 < M / S := div_pos hM hS
  have hd : 0 < (M / S) ^ σ := Real.rpow_pos_of_pos hr _
  have hterm (l : Fin L) :
      Q l * optimalTaskMass σ M Q l ^ (1 - σ) =
        optimalTaskMass σ M Q l / (M / S) ^ σ := by
    rw [Real.rpow_one_sub' (optimalTaskMass_pos σ M Q hL hM hQ l).le
      (ne_of_gt (sub_pos.mpr hσ.2)),
      optimalTaskMass_power σ M Q hσ.1 hL hM hQ l]
    change Q l * (optimalTaskMass σ M Q l / ((M / S) ^ σ * Q l)) = _
    field_simp [ne_of_gt hd, ne_of_gt (hQ l)] <;> ring
  unfold massPayoff
  calc
    (∑ l, Q l * optimalTaskMass σ M Q l ^ (1 - σ)) =
        ∑ l, optimalTaskMass σ M Q l / (M / S) ^ σ :=
      Finset.sum_congr rfl (fun l _ => hterm l)
    _ = M / (M / S) ^ σ := by
      rw [← Finset.sum_div, optimalTaskMass_sum σ M Q hL hQ]
    _ = M ^ (1 - σ) * S ^ σ := by
      rw [Real.div_rpow hM.le hS.le,
        Real.rpow_one_sub' hM.le (ne_of_gt (sub_pos.mpr hσ.2))]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hM σ),
        ne_of_gt (Real.rpow_pos_of_pos hS σ)] <;> ring

end
end Lemma2Replication
end BBS2026

#print axioms BBS2026.Lemma2Replication.massPayoff_hasDerivAt
#print axioms BBS2026.Lemma2Replication.taskMarginal_hasDerivAt
#print axioms BBS2026.Lemma2Replication.qualityMoment_pos
#print axioms BBS2026.Lemma2Replication.optimalTaskMass_pos
#print axioms BBS2026.Lemma2Replication.optimalTaskMass_sum
#print axioms BBS2026.Lemma2Replication.optimalTaskMass_power
#print axioms BBS2026.Lemma2Replication.optimalTaskMass_marginal
#print axioms BBS2026.Lemma2Replication.taskMass_eq_of_commonRatio
#print axioms BBS2026.Lemma2Replication.massPayoff_support
#print axioms BBS2026.Lemma2Replication.optimalTaskMass_maximizes
#print axioms BBS2026.Lemma2Replication.optimalTaskMass_payoff
