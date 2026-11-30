import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.ReducedCostLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# BBS2026 — REP-LEM03, step 4: Analytical solution of the reduced problem

Source: Bergemann, Bonatti and Smolin, *Menu Pricing of Large Language
Models*, arXiv:2502.07736v2 (2026), Appendix A, proof of Lemma 3,
p. 37 (PDF page 38), immediately after the reduced scalar minimization.

The paper gives the two optimal productivity targets after an omitted
calculation. We keep its exact formulas, using τ for the fine-tuning
homogeneity degree and eFine for the fine-tuning unit cost. For Q > 0,
write R = eFine * σ / (e * τ). The stated solution is
  a = Q^(σ/(σ+τ)) * R^(σ*τ/(σ+τ)),
  b = Q^(τ/(σ+τ)) * R^(-(σ*τ/(σ+τ))).

We check feasibility and the first-order expenditure balance, then fill
in the omitted global-optimality argument. In the log-coordinate t,
feasible positive targets are (a * exp t, b * exp (-t)). At t = 0 the
first-order condition is A/σ = B/τ, with A=e*a^(1/σ), B=eFine*b^(1/τ).
The exponential supporting-line inequality proves sufficiency globally.
This is a technical completion of the paper's scalar calculation, not
a claim that the authors used this particular sufficiency argument.
No reliance on the alternative joint-scaling proof. No new economic
assumptions: positive unit costs and exponents are inherited from the
preceding positive-degree case. The bound σ+τ<1 is not needed in this
calculation. Q=0 is handled explicitly; τ=0 is deferred as in the paper.
-/

namespace BBS2026
namespace Lemma3Replication
noncomputable section

/-- REP-LEM03-D16: The ratio in the authors' optimal productivity formula. -/
def inputCostRatio (e eFine σ τ : ℝ) : ℝ := eFine * σ / (e * τ)

/-- REP-LEM03-D17: The authors' inference productivity Ψ₀. -/
def optimalInferenceOutput (e eFine σ τ Q : ℝ) : ℝ :=
  Real.rpow Q (σ / (σ + τ)) *
    Real.rpow (inputCostRatio e eFine σ τ) (σ * τ / (σ + τ))

/-- REP-LEM03-D18: The authors' fine-tuning productivity Φ₀. -/
def optimalFineOutput (e eFine σ τ Q : ℝ) : ℝ :=
  Real.rpow Q (τ / (σ + τ)) *
    Real.rpow (inputCostRatio e eFine σ τ) (-(σ * τ / (σ + τ)))

/-- REP-LEM03-C01: Positivity of the cost ratio. -/
theorem inputCostRatio_pos (e eFine σ τ : ℝ)
    (he : 0 < e) (hf : 0 < eFine) (hs : 0 < σ) (ht : 0 < τ) :
    0 < inputCostRatio e eFine σ τ := by
  exact div_pos (mul_pos hf hs) (mul_pos he ht)

private theorem log_rpow_pos (x t : ℝ) (hx : 0 < x) :
    Real.log (x ^ t) = Real.log x * t := by
  change Real.log (x ^ t) = _
  rw [Real.rpow_def_of_pos hx, Real.log_exp]

private theorem eq_of_log_eq_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Real.log x = Real.log y) : x = y := by
  calc
    x = Real.exp (Real.log x) := (Real.exp_log hx).symm
    _ = Real.exp (Real.log y) := congrArg Real.exp h
    _ = y := Real.exp_log hy

/-- REP-LEM03-C02: The stated targets are positive when Q is positive. -/
theorem optimalOutputs_pos (e eFine σ τ Q : ℝ)
    (he : 0 < e) (hf : 0 < eFine) (hs : 0 < σ) (ht : 0 < τ) (hQ : 0 < Q) :
    0 < optimalInferenceOutput e eFine σ τ Q ∧
      0 < optimalFineOutput e eFine σ τ Q := by
  have hR := inputCostRatio_pos e eFine σ τ he hf hs ht
  exact ⟨mul_pos (Real.rpow_pos_of_pos hQ _) (Real.rpow_pos_of_pos hR _),
    mul_pos (Real.rpow_pos_of_pos hQ _) (Real.rpow_pos_of_pos hR _)⟩

/-- REP-LEM03-C03: Logarithms of the paper's two productivity targets. -/
theorem optimalOutputs_logs (e eFine σ τ Q : ℝ)
    (he : 0 < e) (hf : 0 < eFine) (hs : 0 < σ) (ht : 0 < τ) (hQ : 0 < Q) :
    Real.log (optimalInferenceOutput e eFine σ τ Q) =
      Real.log Q * (σ / (σ + τ)) +
        Real.log (inputCostRatio e eFine σ τ) * (σ * τ / (σ + τ)) ∧
    Real.log (optimalFineOutput e eFine σ τ Q) =
      Real.log Q * (τ / (σ + τ)) +
        Real.log (inputCostRatio e eFine σ τ) * (-(σ * τ / (σ + τ))) := by
  have hR := inputCostRatio_pos e eFine σ τ he hf hs ht
  constructor
  · unfold optimalInferenceOutput
    change Real.log (Q ^ (σ / (σ + τ)) *
      inputCostRatio e eFine σ τ ^ (σ * τ / (σ + τ))) = _
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hQ _))
      (ne_of_gt (Real.rpow_pos_of_pos hR _)), log_rpow_pos Q _ hQ,
      log_rpow_pos (inputCostRatio e eFine σ τ) _ hR]
  · unfold optimalFineOutput
    change Real.log (Q ^ (τ / (σ + τ)) *
      inputCostRatio e eFine σ τ ^ (-(σ * τ / (σ + τ)))) = _
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hQ _))
      (ne_of_gt (Real.rpow_pos_of_pos hR _)), log_rpow_pos Q _ hQ,
      log_rpow_pos (inputCostRatio e eFine σ τ) _ hR]

/-- REP-LEM03-C04: The displayed solution satisfies the constraint a*b=Q. -/
theorem optimalOutputs_product (e eFine σ τ Q : ℝ)
    (he : 0 < e) (hf : 0 < eFine) (hs : 0 < σ) (ht : 0 < τ) (hQ : 0 < Q) :
    optimalInferenceOutput e eFine σ τ Q *
      optimalFineOutput e eFine σ τ Q = Q := by
  obtain ⟨ha, hb⟩ := optimalOutputs_pos e eFine σ τ Q he hf hs ht hQ
  obtain ⟨hla, hlb⟩ := optimalOutputs_logs e eFine σ τ Q he hf hs ht hQ
  apply eq_of_log_eq_pos (mul_pos ha hb) hQ
  rw [Real.log_mul (ne_of_gt ha) (ne_of_gt hb), hla, hlb]
  field_simp [ne_of_gt (add_pos hs ht)] <;> ring

private theorem log_inputCostRatio (e eFine σ τ : ℝ)
    (he : 0 < e) (hf : 0 < eFine) (hs : 0 < σ) (ht : 0 < τ) :
    Real.log (inputCostRatio e eFine σ τ) =
      Real.log eFine + Real.log σ - (Real.log e + Real.log τ) := by
  unfold inputCostRatio
  rw [Real.log_div (ne_of_gt (mul_pos hf hs)) (ne_of_gt (mul_pos he ht)),
    Real.log_mul (ne_of_gt hf) (ne_of_gt hs),
    Real.log_mul (ne_of_gt he) (ne_of_gt ht)]

private theorem log_expenditure_per_degree (a e s : ℝ)
    (ha : 0 < a) (he : 0 < e) (hs : 0 < s) :
    Real.log ((a ^ (1 / s) * e) / s) =
      Real.log a * (1 / s) + Real.log e - Real.log s := by
  have hp := Real.rpow_pos_of_pos ha (1 / s)
  rw [Real.log_div (ne_of_gt (mul_pos hp he)) (ne_of_gt hs),
    Real.log_mul (ne_of_gt hp) (ne_of_gt he), log_rpow_pos a _ ha]

/-- REP-LEM03-C05: First-order expenditure balance of the paper's solution.
This is the stationarity condition in the feasible log-coordinate. -/
theorem optimalOutputs_balance (e eFine σ τ Q : ℝ)
    (he : 0 < e) (hf : 0 < eFine) (hs : 0 < σ) (ht : 0 < τ) (hQ : 0 < Q) :
    (Real.rpow (optimalInferenceOutput e eFine σ τ Q) (1 / σ) * e) / σ =
      (Real.rpow (optimalFineOutput e eFine σ τ Q) (1 / τ) * eFine) / τ := by
  obtain ⟨ha, hb⟩ := optimalOutputs_pos e eFine σ τ Q he hf hs ht hQ
  obtain ⟨hla, hlb⟩ := optimalOutputs_logs e eFine σ τ Q he hf hs ht hQ
  apply eq_of_log_eq_pos
    (div_pos (mul_pos (Real.rpow_pos_of_pos ha _) he) hs)
    (div_pos (mul_pos (Real.rpow_pos_of_pos hb _) hf) ht)
  rw [log_expenditure_per_degree _ e σ ha he hs,
    log_expenditure_per_degree _ eFine τ hb hf ht, hla, hlb,
    log_inputCostRatio e eFine σ τ he hf hs ht]
  field_simp [ne_of_gt hs, ne_of_gt ht, ne_of_gt (add_pos hs ht)] <;> ring

/-- REP-LEM03-C06: The derivative in the feasible log-coordinate at zero.
A and B are the two expenditures at a fixed positive feasible pair. -/
theorem reducedLogObjective_hasDerivAt_zero (A B σ τ : ℝ) :
    HasDerivAt (fun t : ℝ => A * Real.exp (t / σ) + B * Real.exp (-t / τ))
      (A / σ - B / τ) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => t / σ) (1 / σ) 0 :=
    (hasDerivAt_id (0 : ℝ)).div_const σ
  have h₂ : HasDerivAt (fun t : ℝ => -t / τ) (-1 / τ) 0 :=
    (hasDerivAt_id (0 : ℝ)).neg.div_const τ
  have h₃ := ((Real.hasDerivAt_exp ((0 : ℝ) / σ)).comp 0 h₁).const_mul A
  have h₄ := ((Real.hasDerivAt_exp (-(0 : ℝ) / τ)).comp 0 h₂).const_mul B
  have h : HasDerivAt
      (fun t : ℝ => A * Real.exp (t / σ) + B * Real.exp (-t / τ))
      (A * (Real.exp ((0 : ℝ) / σ) * (1 / σ)) +
        B * (Real.exp (-(0 : ℝ) / τ) * (-1 / τ))) 0 :=
    h₃.add h₄
  have heq : A * (Real.exp ((0 : ℝ) / σ) * (1 / σ)) +
        B * (Real.exp (-(0 : ℝ) / τ) * (-1 / τ)) = A / σ - B / τ := by
    simp [div_eq_mul_inv]
    ring
  exact heq ▸ h

/-- REP-LEM03-C07: A change of positive productivity is a change of
expenditure by an exponential of the corresponding logarithmic shift. -/
theorem rpow_logShift (u a s : ℝ) (hu : 0 < u) (ha : 0 < a) :
    Real.rpow u (1 / s) =
      Real.rpow a (1 / s) * Real.exp ((Real.log u - Real.log a) / s) := by
  change u ^ (1 / s) = a ^ (1 / s) * _
  rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos ha, ← Real.exp_add]
  congr 1
  ring

/-- REP-LEM03-C08: First-order balance is sufficient for a global minimum
of the reduced problem. This supplies the omitted sufficiency argument. -/
theorem reducedMinimizer_of_balance (e eFine σ τ Q a b : ℝ)
    (he : 0 < e) (hf : 0 < eFine) (hs : 0 < σ) (ht : 0 < τ)
    (hQ : 0 < Q) (ha : 0 < a) (hb : 0 < b) (hab : a * b = Q)
    (hbal : (Real.rpow a (1 / σ) * e) / σ =
      (Real.rpow b (1 / τ) * eFine) / τ) :
    IsReducedCostMinimizer e eFine σ τ Q a b := by
  refine ⟨ha.le, hb.le, hab, ?_⟩
  intro u v hu hv huv
  have hprod : 0 < u * v := huv.symm ▸ hQ
  have hu' : 0 < u := by
    rcases eq_or_lt_of_le hu with h | h
    · rw [← h, zero_mul] at hprod
      exact (lt_irrefl 0 hprod).elim
    · exact h
  have hv' : 0 < v := by
    rcases eq_or_lt_of_le hv with h | h
    · rw [← h, mul_zero] at hprod
      exact (lt_irrefl 0 hprod).elim
    · exact h
  have hsum : Real.log u + Real.log v = Real.log a + Real.log b := by
    rw [← Real.log_mul (ne_of_gt hu') (ne_of_gt hv'),
      ← Real.log_mul (ne_of_gt ha) (ne_of_gt hb), huv, hab]
  let A := Real.rpow a (1 / σ) * e
  let B := Real.rpow b (1 / τ) * eFine
  let l := Real.log u - Real.log a
  let m := Real.log v - Real.log b
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg ha.le _) he.le
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hb.le _) hf.le
  have hlm : l + m = 0 := by
    dsimp [l, m]
    linarith
  have hbal' : A / σ = B / τ := hbal
  have h₁ : A + (A / σ) * l ≤ Real.rpow u (1 / σ) * e := by
    calc
      A + (A / σ) * l = A * (l / σ + 1) := by ring
      _ ≤ A * Real.exp (l / σ) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hA
      _ = Real.rpow u (1 / σ) * e := by
        dsimp only [A, l]
        rw [rpow_logShift u a σ hu' ha]
        ring
  have h₂ : B + (B / τ) * m ≤ Real.rpow v (1 / τ) * eFine := by
    calc
      B + (B / τ) * m = B * (m / τ + 1) := by ring
      _ ≤ B * Real.exp (m / τ) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hB
      _ = Real.rpow v (1 / τ) * eFine := by
        dsimp only [B, m]
        rw [rpow_logShift v b τ hv' hb]
        ring
  have hcancel : (A / σ) * l + (B / τ) * m = 0 := by
    rw [← hbal', ← mul_add, hlm, mul_zero]
  change A + B ≤ Real.rpow u (1 / σ) * e + Real.rpow v (1 / τ) * eFine
  linarith [h₁, h₂, hcancel]

/-- REP-LEM03-C09: The paper's displayed pair is globally cost-minimizing. -/
theorem optimalOutputs_minimizer (e eFine σ τ Q : ℝ)
    (he : 0 < e) (hf : 0 < eFine) (hs : 0 < σ) (ht : 0 < τ) (hQ : 0 < Q) :
    IsReducedCostMinimizer e eFine σ τ Q
      (optimalInferenceOutput e eFine σ τ Q) (optimalFineOutput e eFine σ τ Q) := by
  obtain ⟨ha, hb⟩ := optimalOutputs_pos e eFine σ τ Q he hf hs ht hQ
  exact reducedMinimizer_of_balance e eFine σ τ Q _ _ he hf hs ht hQ ha hb
    (optimalOutputs_product e eFine σ τ Q he hf hs ht hQ)
    (optimalOutputs_balance e eFine σ τ Q he hf hs ht hQ)

/-- REP-LEM03-C10: The reduced infimum is attained at the displayed pair. -/
theorem reducedCost_eq_optimalOutputs (e eFine σ τ Q : ℝ)
    (he : 0 < e) (hf : 0 < eFine) (hs : 0 < σ) (ht : 0 < τ) (hQ : 0 < Q) :
    reducedCost e eFine σ τ Q =
      reducedExpenditure e eFine σ τ
        (optimalInferenceOutput e eFine σ τ Q) (optimalFineOutput e eFine σ τ Q) :=
  reducedCost_eq_expenditure e eFine σ τ Q _ _
    (optimalOutputs_minimizer e eFine σ τ Q he hf hs ht hQ)

/-- REP-LEM03-C11: The zero-quality problem is minimized by (0,0). -/
theorem reducedZero_minimizer (e eFine σ τ : ℝ)
    (he : 0 ≤ e) (hf : 0 ≤ eFine) (hs : 0 < σ) (ht : 0 < τ) :
    IsReducedCostMinimizer e eFine σ τ 0 0 0 := by
  refine ⟨le_refl 0, le_refl 0, zero_mul 0, ?_⟩
  intro u v hu hv huv
  unfold reducedExpenditure
  change (0 : ℝ) ^ (1 / σ) * e + (0 : ℝ) ^ (1 / τ) * eFine ≤
    Real.rpow u (1 / σ) * e + Real.rpow v (1 / τ) * eFine
  rw [Real.zero_rpow (ne_of_gt (one_div_pos.mpr hs)),
    Real.zero_rpow (ne_of_gt (one_div_pos.mpr ht)), zero_mul, zero_mul, add_zero]
  exact add_nonneg (mul_nonneg (Real.rpow_nonneg hu _) he)
    (mul_nonneg (Real.rpow_nonneg hv _) hf)

end
end Lemma3Replication
end BBS2026

#print axioms BBS2026.Lemma3Replication.inputCostRatio_pos
#print axioms BBS2026.Lemma3Replication.optimalOutputs_pos
#print axioms BBS2026.Lemma3Replication.optimalOutputs_logs
#print axioms BBS2026.Lemma3Replication.optimalOutputs_product
#print axioms BBS2026.Lemma3Replication.optimalOutputs_balance
#print axioms BBS2026.Lemma3Replication.reducedLogObjective_hasDerivAt_zero
#print axioms BBS2026.Lemma3Replication.rpow_logShift
#print axioms BBS2026.Lemma3Replication.reducedMinimizer_of_balance
#print axioms BBS2026.Lemma3Replication.optimalOutputs_minimizer
#print axioms BBS2026.Lemma3Replication.reducedCost_eq_optimalOutputs
#print axioms BBS2026.Lemma3Replication.reducedZero_minimizer
