import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.UnitCostLemmas

/-!
# BBS2026 — REP-LEM03, step 2: Separate homogeneous cost scaling

Source: Bergemann, Bonatti and Smolin, *Menu Pricing of Large Language
Models*, arXiv:2502.07736v2 (2026), Appendix A, proof of Lemma 3,
p. 37 (PDF page 38), immediately after the separate unit-cost indices.

For a technology F homogeneous of positive degree s, the authors scale
its unit-output cost minimizer d by q^(1/s). The resulting minimum cost
is q^(1/s) times the unit-cost index. We prove the result for a single
technology, then instantiate it separately for inference and fine-tuning.
This is the authors' decomposition, not joint scaling of the two inputs.

The rescaling comparison with an arbitrary feasible bundle fills in the
optimality argument implicit in the paper. We handle q = 0 explicitly.
No new closedness or concavity assumptions are needed here: the preceding
module establishes the unit-cost minimizer under its own hypotheses.
The zero-degree fine-tuning case is deferred to the authors' separate case.
-/

open scoped BigOperators

namespace BBS2026
namespace Lemma3Replication
noncomputable section

/-- REP-LEM03-D06: Cost of reaching at least target output q. -/
def inputCost {n : ℕ} (F : TokenVector n → ℝ)
    (c : Fin n → ℝ) (q : ℝ) : ℝ :=
  sInf (attainableCosts F c q)

/-- REP-LEM03-D07: The authors' scaled unit input vector. -/
def scaledUnitInput {n : ℕ} (s q : ℝ) (hq : 0 ≤ q)
    (d : TokenVector n) : TokenVector n :=
  scaleTokens (Real.rpow q (1 / s)) (Real.rpow_nonneg hq _) d

/-- REP-LEM03-S01: Positive-degree scaling inverts the output target. -/
theorem targetScale_power (s q : ℝ) (hs : 0 < s) (hq : 0 < q) :
    Real.rpow (Real.rpow q (1 / s)) s = q := by
  change (q ^ (1 / s)) ^ s = q
  rw [← Real.rpow_mul hq.le,
    show (1 / s) * s = 1 by exact div_mul_cancel₀ 1 (ne_of_gt hs),
    Real.rpow_one]

/-- REP-LEM03-S02: Positive scaling has an inverse on nonnegative inputs. -/
theorem unitScale_inverse_cancel {n : ℕ} (a : ℝ) (ha : 0 < a)
    (x : TokenVector n) :
    scaleTokens a ha.le (scaleTokens a⁻¹ (inv_nonneg.mpr ha.le) x) = x := by
  apply Subtype.ext
  funext j
  change a * (a⁻¹ * x.val j) = x.val j
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ha), one_mul]

/-- REP-LEM03-S03: The unit vector scaled by q^(1/s) produces exactly q. -/
theorem scaledUnitInput_output {n : ℕ} (F : TokenVector n → ℝ)
    (s q : ℝ) (hs : 0 < s) (hq : 0 < q)
    (hhom : HomogeneousInference F s) (d : TokenVector n)
    (hd : F d = 1) : F (scaledUnitInput s q hq.le d) = q := by
  have ha : 0 < Real.rpow q (1 / s) := Real.rpow_pos_of_pos hq _
  change F (scaleTokens (Real.rpow q (1 / s)) ha.le d) = q
  calc
    F (scaleTokens (Real.rpow q (1 / s)) ha.le d) =
        Real.rpow (Real.rpow q (1 / s)) s * F d :=
      hhom _ ha d
    _ = q := by rw [targetScale_power s q hs hq, hd, mul_one]

/-- REP-LEM03-S04: The scaled unit-cost minimizer minimizes cost at q.
The comparison takes any q-feasible input back to the unit-output problem. -/
theorem scaledUnitInput_minimizer {n : ℕ} (F : TokenVector n → ℝ)
    (s q : ℝ) (hs : 0 < s) (hq : 0 < q)
    (hhom : HomogeneousInference F s) (c : Fin n → ℝ)
    (hc : ∀ j, 0 < c j) (d : TokenVector n)
    (hd : IsInputCostMinimizer F c 1 d) :
    IsInputCostMinimizer F c q (scaledUnitInput s q hq.le d) := by
  have hd1 := unitCostMinimizer_output_eq_one F s hs hhom c hc d hd
  refine ⟨(scaledUnitInput_output F s q hs hq hhom d hd1).ge, ?_⟩
  intro y hy
  let a : ℝ := Real.rpow q (1 / s)
  have ha : 0 < a := Real.rpow_pos_of_pos hq _
  let y₀ : TokenVector n := scaleTokens a⁻¹ (inv_nonneg.mpr ha.le) y
  have hback : scaleTokens a ha.le y₀ = y := unitScale_inverse_cancel a ha y
  have hyprod : F y = q * F y₀ := by
    calc
      F y = F (scaleTokens a ha.le y₀) := congrArg F hback.symm
      _ = Real.rpow a s * F y₀ := hhom a ha y₀
      _ = q * F y₀ := by rw [show Real.rpow a s = q from targetScale_power s q hs hq]
  have hy₀ : 1 ≤ F y₀ := by
    rw [hyprod] at hy
    by_contra hn
    have hlt : q * F y₀ < q * 1 :=
      mul_lt_mul_of_pos_left (lt_of_not_ge hn) hq
    rw [mul_one] at hlt
    exact (not_lt_of_ge hy) hlt
  have hcost : expenditure c d ≤ expenditure c y₀ := hd.2 y₀ hy₀
  change expenditure c (scaleTokens a ha.le d) ≤ expenditure c y
  calc
    expenditure c (scaleTokens a ha.le d) = a * expenditure c d :=
      expenditure_scale c a ha.le d
    _ ≤ a * expenditure c y₀ := mul_le_mul_of_nonneg_left hcost ha.le
    _ = expenditure c (scaleTokens a ha.le y₀) :=
      (expenditure_scale c a ha.le y₀).symm
    _ = expenditure c y := congrArg (expenditure c) hback

/-- REP-LEM03-S05: General attained minimum equals the target cost infimum. -/
theorem inputCost_eq_expenditure {n : ℕ} (F : TokenVector n → ℝ)
    (c : Fin n → ℝ) (q : ℝ) (x : TokenVector n)
    (hx : IsInputCostMinimizer F c q x) :
    inputCost F c q = expenditure c x := by
  have hleast : IsLeast (attainableCosts F c q) (expenditure c x) := by
    constructor
    · exact ⟨x, hx.1, rfl⟩
    · intro b hb
      obtain ⟨y, hy, hb'⟩ := hb
      exact (hx.2 y hy).trans_eq hb'
  unfold inputCost
  exact hleast.csInf_eq

/-- REP-LEM03-S06: At positive targets, cost is the scaled unit-cost index. -/
theorem inputCost_power_pos {n : ℕ} (F : TokenVector n → ℝ)
    (s q : ℝ) (hs : 0 < s) (hq : 0 < q)
    (hhom : HomogeneousInference F s) (c : Fin n → ℝ)
    (hc : ∀ j, 0 < c j) (d : TokenVector n)
    (hd : IsInputCostMinimizer F c 1 d) :
    inputCost F c q = Real.rpow q (1 / s) * unitCost F c := by
  have hm := scaledUnitInput_minimizer F s q hs hq hhom c hc d hd
  rw [inputCost_eq_expenditure F c q _ hm, unitCost_eq_expenditure F c d hd]
  unfold scaledUnitInput
  exact expenditure_scale c _ _ d

/-- REP-LEM03-S07: Zero input has zero expenditure. -/
theorem expenditure_zeroTokens {n : ℕ} (c : Fin n → ℝ) :
    expenditure c (zeroTokens n) = 0 := by
  unfold expenditure zeroTokens
  simp

/-- REP-LEM03-S08: Zero target is attained at zero input. -/
theorem zeroTarget_minimizer {n : ℕ} (F : TokenVector n → ℝ)
    (s : ℝ) (hs : 0 < s) (hhom : HomogeneousInference F s)
    (c : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) :
    IsInputCostMinimizer F c 0 (zeroTokens n) := by
  constructor
  · rw [inference_zero_of_homogeneity F s hs hhom]
  · intro y _
    rw [expenditure_zeroTokens]
    exact expenditure_nonneg c hc y

/-- REP-LEM03-S09: The power-cost identity includes q = 0. -/
theorem inputCost_power {n : ℕ} (F : TokenVector n → ℝ)
    (s q : ℝ) (hs : 0 < s) (hq : 0 ≤ q)
    (hhom : HomogeneousInference F s) (c : Fin n → ℝ)
    (hc : ∀ j, 0 < c j) (d : TokenVector n)
    (hd : IsInputCostMinimizer F c 1 d) :
    inputCost F c q = Real.rpow q (1 / s) * unitCost F c := by
  rcases eq_or_lt_of_le hq with hzero | hpos
  · subst q
    have hm := zeroTarget_minimizer F s hs hhom c (fun j => (hc j).le)
    rw [inputCost_eq_expenditure F c 0 _ hm, expenditure_zeroTokens]
    change 0 = (0 : ℝ) ^ (1 / s) * unitCost F c
    rw [Real.zero_rpow (ne_of_gt (one_div_pos.mpr hs)), zero_mul]
  · exact inputCost_power_pos F s q hs hpos hhom c hc d hd

/-- REP-LEM03-S10: The two separate cost identities in Appendix A, p. 37.
Both exponents are positive in this part of the authors' argument. -/
theorem separate_inputCost_powers {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ τ a b : ℝ) (hσ : 0 < σ) (hτ : 0 < τ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hΨ : HomogeneousInference Ψ σ) (hΦ : HomogeneousInference Φ τ)
    (c : Fin J → ℝ) (ĉ : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (hĉ : ∀ k, 0 < ĉ k)
    (d : TokenVector J) (dFine : TokenVector K)
    (hd : IsInputCostMinimizer Ψ c 1 d)
    (hdFine : IsInputCostMinimizer Φ ĉ 1 dFine) :
    inputCost Ψ c a = Real.rpow a (1 / σ) * unitCost Ψ c ∧
    inputCost Φ ĉ b = Real.rpow b (1 / τ) * unitCost Φ ĉ := by
  exact ⟨inputCost_power Ψ σ a hσ ha hΨ c hc d hd,
    inputCost_power Φ τ b hτ hb hΦ ĉ hĉ dFine hdFine⟩

end
end Lemma3Replication
end BBS2026

#print axioms BBS2026.Lemma3Replication.targetScale_power
#print axioms BBS2026.Lemma3Replication.unitScale_inverse_cancel
#print axioms BBS2026.Lemma3Replication.scaledUnitInput_output
#print axioms BBS2026.Lemma3Replication.scaledUnitInput_minimizer
#print axioms BBS2026.Lemma3Replication.inputCost_eq_expenditure
#print axioms BBS2026.Lemma3Replication.inputCost_power_pos
#print axioms BBS2026.Lemma3Replication.expenditure_zeroTokens
#print axioms BBS2026.Lemma3Replication.zeroTarget_minimizer
#print axioms BBS2026.Lemma3Replication.inputCost_power
#print axioms BBS2026.Lemma3Replication.separate_inputCost_powers
