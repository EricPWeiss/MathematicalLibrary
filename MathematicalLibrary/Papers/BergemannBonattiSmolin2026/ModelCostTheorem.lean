import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.OptimalTokenMixLemmas

/-!
# BBS2026 — REP-LEM03, steps 6–7: Model-specific cost function

Source: Bergemann, Bonatti and Smolin, *Menu Pricing of Large Language
Models*, arXiv:2502.07736v2 (2026), Section 5.1, Lemma 3; Appendix A,
pp. 37–38 (PDF pp. 38–39), the final displayed cost expressions.

We substitute the authors' optimal productivity targets into their
reduced expenditure, reproduce their exact coefficient C₀, and use
the already established equality of the original and reduced problems.
For τ = 0 we reproduce the authors' constant positive fine-tuning
technology case, without inferring constancy from degree-zero
homogeneity alone. The closed-unit-superlevel hypotheses in the
positive-degree case are the explicitly documented attainment
conditions from UnitCostLemmas, not silently attributed to the paper.
No alternative joint-scaling proof, generalization, or extension.
-/

namespace BBS2026
namespace Lemma3Replication
noncomputable section

/-- REP-LEM03-D19: The exact coefficient C₀ displayed on p. 37. -/
def paperCostCoefficient (e eFine σ τ : ℝ) : ℝ :=
  e ^ (σ / (σ + τ)) * eFine ^ (τ / (σ + τ)) *
    ((σ / τ) ^ (τ / (σ + τ)) + (τ / σ) ^ (σ / (σ + τ)))

private theorem log_power (x t : ℝ) (hx : 0 < x) :
    Real.log (x ^ t) = Real.log x * t := by
  rw [Real.rpow_def_of_pos hx, Real.log_exp]

private theorem positive_eq_of_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Real.log x = Real.log y) : x = y := by
  calc
    x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ = Real.exp (Real.log y) := congrArg Real.exp h
    _ = y := Real.exp_log hy

private theorem ratio_log (e f σ τ : ℝ)
    (he : 0 < e) (hf : 0 < f) (hs : 0 < σ) (ht : 0 < τ) :
    Real.log (inputCostRatio e f σ τ) =
      Real.log f + Real.log σ - (Real.log e + Real.log τ) := by
  unfold inputCostRatio
  rw [Real.log_div (ne_of_gt (mul_pos hf hs)) (ne_of_gt (mul_pos he ht)),
    Real.log_mul (ne_of_gt hf) (ne_of_gt hs),
    Real.log_mul (ne_of_gt he) (ne_of_gt ht)]

/-- REP-LEM03-K01: The inference contribution to the displayed coefficient. -/
theorem inferenceCoefficient_eq (e f σ τ : ℝ)
    (he : 0 < e) (hf : 0 < f) (hs : 0 < σ) (ht : 0 < τ) :
    e * inputCostRatio e f σ τ ^ (τ / (σ + τ)) =
      e ^ (σ / (σ + τ)) * f ^ (τ / (σ + τ)) *
        (σ / τ) ^ (τ / (σ + τ)) := by
  have hR := inputCostRatio_pos e f σ τ he hf hs ht
  have hE := Real.rpow_pos_of_pos he (σ / (σ + τ))
  have hF := Real.rpow_pos_of_pos hf (τ / (σ + τ))
  have hD := div_pos hs ht
  have hDpow := Real.rpow_pos_of_pos hD (τ / (σ + τ))
  have hRpow := Real.rpow_pos_of_pos hR (τ / (σ + τ))
  apply positive_eq_of_log (mul_pos he hRpow) (mul_pos (mul_pos hE hF) hDpow)
  rw [Real.log_mul (ne_of_gt he) (ne_of_gt hRpow),
    Real.log_mul (ne_of_gt (mul_pos hE hF)) (ne_of_gt hDpow),
    Real.log_mul (ne_of_gt hE) (ne_of_gt hF),
    log_power _ _ hR, log_power _ _ he, log_power _ _ hf, log_power _ _ hD,
    ratio_log e f σ τ he hf hs ht,
    Real.log_div (ne_of_gt hs) (ne_of_gt ht)]
  field_simp [ne_of_gt (add_pos hs ht)] <;> ring

/-- REP-LEM03-K02: The fine-tuning contribution to the displayed coefficient. -/
theorem fineCoefficient_eq (e f σ τ : ℝ)
    (he : 0 < e) (hf : 0 < f) (hs : 0 < σ) (ht : 0 < τ) :
    f * inputCostRatio e f σ τ ^ (-σ / (σ + τ)) =
      e ^ (σ / (σ + τ)) * f ^ (τ / (σ + τ)) *
        (τ / σ) ^ (σ / (σ + τ)) := by
  have hR := inputCostRatio_pos e f σ τ he hf hs ht
  have hE := Real.rpow_pos_of_pos he (σ / (σ + τ))
  have hF := Real.rpow_pos_of_pos hf (τ / (σ + τ))
  have hD := div_pos ht hs
  have hDpow := Real.rpow_pos_of_pos hD (σ / (σ + τ))
  have hRpow := Real.rpow_pos_of_pos hR (-σ / (σ + τ))
  apply positive_eq_of_log (mul_pos hf hRpow) (mul_pos (mul_pos hE hF) hDpow)
  rw [Real.log_mul (ne_of_gt hf) (ne_of_gt hRpow),
    Real.log_mul (ne_of_gt (mul_pos hE hF)) (ne_of_gt hDpow),
    Real.log_mul (ne_of_gt hE) (ne_of_gt hF),
    log_power _ _ hR, log_power _ _ he, log_power _ _ hf, log_power _ _ hD,
    ratio_log e f σ τ he hf hs ht,
    Real.log_div (ne_of_gt ht) (ne_of_gt hs)]
  field_simp [ne_of_gt (add_pos hs ht)] <;> ring

/-- REP-LEM03-K03: The coefficient obtained by substitution agrees
with the factored expression displayed in the paper. -/
theorem paperCostCoefficient_eq (e f σ τ : ℝ)
    (he : 0 < e) (hf : 0 < f) (hs : 0 < σ) (ht : 0 < τ) :
    e * inputCostRatio e f σ τ ^ (τ / (σ + τ)) +
      f * inputCostRatio e f σ τ ^ (-σ / (σ + τ)) =
        paperCostCoefficient e f σ τ := by
  rw [inferenceCoefficient_eq e f σ τ he hf hs ht,
    fineCoefficient_eq e f σ τ he hf hs ht]
  unfold paperCostCoefficient
  ring

/-- REP-LEM03-K04: Strict positivity of the authors' cost coefficient. -/
theorem paperCostCoefficient_pos (e f σ τ : ℝ)
    (he : 0 < e) (hf : 0 < f) (hs : 0 < σ) (ht : 0 < τ) :
    0 < paperCostCoefficient e f σ τ := by
  unfold paperCostCoefficient
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos hf _))
    (add_pos (Real.rpow_pos_of_pos (div_pos hs ht) _)
      (Real.rpow_pos_of_pos (div_pos ht hs) _))

/-- REP-LEM03-K05: Substitute the exact optimal targets into the
reduced expenditure, including the zero-quality boundary. -/
theorem reducedCost_paperFormula (e f σ τ Q : ℝ)
    (he : 0 < e) (hf : 0 < f) (hs : 0 < σ) (ht : 0 < τ)
    (hQ : 0 ≤ Q) :
    reducedCost e f σ τ Q = paperCostCoefficient e f σ τ * Q ^ (1 / (σ + τ)) := by
  rcases eq_or_lt_of_le hQ with hzero | hpos
  · subst Q
    rw [reducedCost_eq_expenditure e f σ τ 0 0 0
      (reducedZero_minimizer e f σ τ he.le hf.le hs ht)]
    unfold reducedExpenditure
    change (0 : ℝ) ^ (1 / σ) * e + (0 : ℝ) ^ (1 / τ) * f =
      paperCostCoefficient e f σ τ * (0 : ℝ) ^ (1 / (σ + τ))
    rw [Real.zero_rpow (ne_of_gt (one_div_pos.mpr hs)),
      Real.zero_rpow (ne_of_gt (one_div_pos.mpr ht)),
      Real.zero_rpow (ne_of_gt (one_div_pos.mpr (add_pos hs ht)))]
    ring
  · rw [reducedCost_eq_optimalOutputs e f σ τ Q he hf hs ht hpos]
    unfold reducedExpenditure
    rw [optimalInferenceOutput_scale e f σ τ Q he hf hs ht hpos,
      optimalFineOutput_scale e f σ τ Q he hf hs ht hpos]
    change (Q ^ (1 / (σ + τ)) * inputCostRatio e f σ τ ^ (τ / (σ + τ))) * e +
      (Q ^ (1 / (σ + τ)) * inputCostRatio e f σ τ ^ (-σ / (σ + τ))) * f =
      paperCostCoefficient e f σ τ * Q ^ (1 / (σ + τ))
    rw [← paperCostCoefficient_eq e f σ τ he hf hs ht]
    ring

/-- REP-LEM03-K06: Positive-degree case with the unit minimizers
from the first step of Appendix A. -/
theorem modelCost_paperFormula {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ τ : ℝ) (hs : 0 < σ) (ht : 0 < τ)
    (hΨ : HomogeneousInference Ψ σ) (hΦ : HomogeneousInference Φ τ)
    (hΨnonneg : NonnegativeTechnology Ψ) (hΦnonneg : NonnegativeTechnology Φ)
    (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (hcFine : ∀ k, 0 < cFine k)
    (d : TokenVector J) (dFine : TokenVector K)
    (hd : IsInputCostMinimizer Ψ c 1 d)
    (hdFine : IsInputCostMinimizer Φ cFine 1 dFine)
    (Q : ℝ) (hQ : 0 ≤ Q) :
    modelCost Ψ Φ c cFine Q =
      paperCostCoefficient (unitCost Ψ c) (unitCost Φ cFine) σ τ *
        Q ^ (1 / (σ + τ)) := by
  have he : 0 < unitCost Ψ c := by
    rw [unitCost_eq_expenditure Ψ c d hd]
    exact expenditure_pos_of_output_pos Ψ σ hs hΨ c hc d
      (zero_lt_one.trans_le hd.1)
  have hf : 0 < unitCost Φ cFine := by
    rw [unitCost_eq_expenditure Φ cFine dFine hdFine]
    exact expenditure_pos_of_output_pos Φ τ ht hΦ cFine hcFine dFine
      (zero_lt_one.trans_le hdFine.1)
  rw [modelCost_eq_reducedCost Ψ Φ σ τ hs ht hΨ hΦ hΨnonneg hΦnonneg
    c cFine hc hcFine d dFine hd hdFine Q hQ]
  exact reducedCost_paperFormula _ _ σ τ Q he hf hs ht hQ

/-- REP-LEM03-K07: Lemma 3, positive fine-tuning degree.
The unit-cost attainment conditions are those documented in step 1.
The stated returns restriction is retained in this final replication
statement even though the cost identity itself does not use it. -/
theorem lemma3_positiveFine {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ τ : ℝ) (hσ : ValidSigma σ) (hτ : 0 < τ) (_hreturns : σ + τ < 1)
    (hΨ : HomogeneousInference Ψ σ) (hΦ : HomogeneousInference Φ τ)
    (hΨnonneg : NonnegativeTechnology Ψ) (hΦnonneg : NonnegativeTechnology Φ)
    (hΨstrict : StrictlyConcaveTechnology Ψ) (hΦstrict : StrictlyConcaveTechnology Φ)
    (hΨclosed : ClosedUnitSuperlevel Ψ) (hΦclosed : ClosedUnitSuperlevel Φ)
    (x₀ : TokenVector J) (z₀ : TokenVector K)
    (hx₀ : 0 < Ψ x₀) (hz₀ : 0 < Φ z₀)
    (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (hcFine : ∀ k, 0 < cFine k) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Q : ℝ, 0 ≤ Q →
      modelCost Ψ Φ c cFine Q = κ * Q ^ (1 / (σ + τ)) := by
  obtain ⟨⟨d, hd, _⟩, he⟩ := unitCost_exists_unique_pos Ψ σ hσ.1
    hΨ hΨstrict c hc hΨclosed x₀ hx₀
  obtain ⟨⟨dFine, hdFine, _⟩, hf⟩ := unitCost_exists_unique_pos Φ τ hτ
    hΦ hΦstrict cFine hcFine hΦclosed z₀ hz₀
  refine ⟨paperCostCoefficient (unitCost Ψ c) (unitCost Φ cFine) σ τ,
    paperCostCoefficient_pos _ _ σ τ he hf hσ.1 hτ, ?_⟩
  intro Q hQ
  exact modelCost_paperFormula Ψ Φ σ τ hσ.1 hτ hΨ hΦ hΨnonneg hΦnonneg
    c cFine hc hcFine d dFine hd hdFine Q hQ

/-- REP-LEM03-Z01: The authors' constant positive fine-tuning case
(Appendix A, p. 38). Set fine-tuning inputs to zero and solve the
inference target Q/φ₀. Constancy is an explicit hypothesis. -/
theorem modelCost_constantFine {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ φ₀ : ℝ) (hs : 0 < σ) (hφ : 0 < φ₀)
    (hΨ : HomogeneousInference Ψ σ) (hΦ : ∀ z, Φ z = φ₀)
    (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (hcFine : ∀ k, 0 ≤ cFine k)
    (d : TokenVector J) (hd : IsInputCostMinimizer Ψ c 1 d)
    (Q : ℝ) (hQ : 0 ≤ Q) :
    modelCost Ψ Φ c cFine Q = Real.rpow (Q / φ₀) (1 / σ) * unitCost Ψ c := by
  obtain ⟨x, hx, hm, hcost⟩ := exists_exactInput_minimizer Ψ σ (Q / φ₀)
    hs (div_nonneg hQ hφ.le) hΨ c hc d hd
  have hgain : gain Ψ Φ x (zeroTokens K) = Q := by
    change Ψ x * Φ (zeroTokens K) = Q
    rw [hx, hΦ (zeroTokens K)]
    exact div_mul_cancel₀ Q (ne_of_gt hφ)
  have hleast : IsLeast (modelCostSet Ψ Φ c cFine Q) (expenditure c x) := by
    constructor
    · refine ⟨x, zeroTokens K, hgain, ?_⟩
      unfold modelExpenditure
      rw [expenditure_zeroTokens, add_zero]
    · intro v hv
      obtain ⟨y, z, hy, hv⟩ := hv
      have hy' : Ψ y = Q / φ₀ := by
        change Ψ y * Φ z = Q at hy
        rw [hΦ z] at hy
        exact (eq_div_iff (ne_of_gt hφ)).2 hy
      calc
        expenditure c x ≤ expenditure c y := hm.2 y hy'.ge
        _ ≤ modelExpenditure c cFine y z :=
          le_add_of_nonneg_right (expenditure_nonneg cFine hcFine z)
        _ = v := hv
  unfold modelCost
  rw [hleast.csInf_eq, hcost]

/-- REP-LEM03-Z02: Lemma 3, the paper's constant fine-tuning case,
with the positive coefficient written in the power-cost form. -/
theorem lemma3_constantFine {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ φ₀ : ℝ) (hσ : ValidSigma σ) (hφ : 0 < φ₀)
    (hΨ : HomogeneousInference Ψ σ) (hΦ : ∀ z, Φ z = φ₀)
    (hΨstrict : StrictlyConcaveTechnology Ψ)
    (hΨclosed : ClosedUnitSuperlevel Ψ)
    (x₀ : TokenVector J) (hx₀ : 0 < Ψ x₀)
    (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (hcFine : ∀ k, 0 < cFine k) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Q : ℝ, 0 ≤ Q →
      modelCost Ψ Φ c cFine Q = κ * Q ^ (1 / σ) := by
  obtain ⟨⟨d, hd, _⟩, he⟩ := unitCost_exists_unique_pos Ψ σ hσ.1
    hΨ hΨstrict c hc hΨclosed x₀ hx₀
  refine ⟨(1 / φ₀) ^ (1 / σ) * unitCost Ψ c,
    mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hφ) _) he, ?_⟩
  intro Q hQ
  rw [modelCost_constantFine Ψ Φ σ φ₀ hσ.1 hφ hΨ hΦ c cFine hc
    (fun k => (hcFine k).le) d hd Q hQ]
  change (Q / φ₀) ^ (1 / σ) * unitCost Ψ c =
    ((1 / φ₀) ^ (1 / σ) * unitCost Ψ c) * Q ^ (1 / σ)
  rw [show Q / φ₀ = Q * (1 / φ₀) by ring,
    Real.mul_rpow hQ (div_nonneg zero_le_one hφ.le)]
  ring

end
end Lemma3Replication
end BBS2026

#print axioms BBS2026.Lemma3Replication.inferenceCoefficient_eq
#print axioms BBS2026.Lemma3Replication.fineCoefficient_eq
#print axioms BBS2026.Lemma3Replication.paperCostCoefficient_eq
#print axioms BBS2026.Lemma3Replication.paperCostCoefficient_pos
#print axioms BBS2026.Lemma3Replication.reducedCost_paperFormula
#print axioms BBS2026.Lemma3Replication.modelCost_paperFormula
#print axioms BBS2026.Lemma3Replication.lemma3_positiveFine
#print axioms BBS2026.Lemma3Replication.modelCost_constantFine
#print axioms BBS2026.Lemma3Replication.lemma3_constantFine
