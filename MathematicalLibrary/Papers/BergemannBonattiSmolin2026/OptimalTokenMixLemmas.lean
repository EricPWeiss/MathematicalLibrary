import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.ReducedCostSolutionLemmas

/-!
# BBS2026 — REP-LEM03, step 5: Explicit optimal token allocations

Source: Bergemann, Bonatti and Smolin, *Menu Pricing of Large Language
Models*, arXiv:2502.07736v2 (2026), Appendix A, proof of Lemma 3,
p. 37 (PDF page 38), displayed optimal token allocation.

For positive degrees σ and τ and positive quality Q, write
R = eFine * σ / (e * τ). The paper recovers
  x*(Q) = Q^(1/(σ+τ)) * R^(τ/(σ+τ)) * d,
  z*(Q) = Q^(1/(σ+τ)) * R^(-σ/(σ+τ)) * dFine.
The vectors d and dFine are the separate unit-output minimizers.
We verify the power identities, then instantiate the separate scaling
theorems at the authors' optimal productivity targets. This supplies
the intermediate algebra and the optimality argument implicit in the
display, without invoking the alternative joint-scaling proof.
No new economic assumptions: the unit-cost minimizers and positive
degrees are inherited from steps 1–4. Zero quality and the constant
fine-tuning case will be handled in the final cost theorem.
-/

namespace BBS2026
namespace Lemma3Replication
noncomputable section

private theorem target_power_factor (q r s t δ : ℝ)
    (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hδ : 0 < δ) :
    (q ^ (s / δ) * r ^ (s * t / δ)) ^ (1 / s) =
      q ^ (1 / δ) * r ^ (t / δ) := by
  have h₁ : (s / δ) * (1 / s) = 1 / δ := by
    field_simp [ne_of_gt hs, ne_of_gt hδ]
  have h₂ : (s * t / δ) * (1 / s) = t / δ := by
    field_simp [ne_of_gt hs, ne_of_gt hδ] <;> ring
  calc
    (q ^ (s / δ) * r ^ (s * t / δ)) ^ (1 / s) =
        (q ^ (s / δ)) ^ (1 / s) * (r ^ (s * t / δ)) ^ (1 / s) :=
      Real.mul_rpow (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg hr.le _) _
    _ = q ^ ((s / δ) * (1 / s)) * r ^ ((s * t / δ) * (1 / s)) := by
      rw [Real.rpow_mul hq.le, Real.rpow_mul hr.le]
    _ = _ := by rw [h₁, h₂]

/-- REP-LEM03-T01: The inference target gives the paper's inference scale. -/
theorem optimalInferenceOutput_scale (e eFine σ τ Q : ℝ)
    (he : 0 < e) (hf : 0 < eFine) (hs : 0 < σ) (ht : 0 < τ)
    (hQ : 0 < Q) :
    Real.rpow (optimalInferenceOutput e eFine σ τ Q) (1 / σ) =
      Real.rpow Q (1 / (σ + τ)) *
        Real.rpow (inputCostRatio e eFine σ τ) (τ / (σ + τ)) := by
  have hR := inputCostRatio_pos e eFine σ τ he hf hs ht
  change (Q ^ (σ / (σ + τ)) *
    inputCostRatio e eFine σ τ ^ (σ * τ / (σ + τ))) ^ (1 / σ) =
      Q ^ (1 / (σ + τ)) * inputCostRatio e eFine σ τ ^ (τ / (σ + τ))
  exact target_power_factor Q _ σ τ (σ + τ) hQ hR hs (add_pos hs ht)

/-- REP-LEM03-T02: The fine-tuning target gives the paper's fine-tuning scale. -/
theorem optimalFineOutput_scale (e eFine σ τ Q : ℝ)
    (he : 0 < e) (hf : 0 < eFine) (hs : 0 < σ) (ht : 0 < τ)
    (hQ : 0 < Q) :
    Real.rpow (optimalFineOutput e eFine σ τ Q) (1 / τ) =
      Real.rpow Q (1 / (σ + τ)) *
        Real.rpow (inputCostRatio e eFine σ τ) (-σ / (σ + τ)) := by
  have hR := inputCostRatio_pos e eFine σ τ he hf hs ht
  change (Q ^ (τ / (σ + τ)) *
    inputCostRatio e eFine σ τ ^ (-(σ * τ / (σ + τ)))) ^ (1 / τ) =
      Q ^ (1 / (σ + τ)) * inputCostRatio e eFine σ τ ^ (-σ / (σ + τ))
  rw [show -(σ * τ / (σ + τ)) = τ * (-σ) / (σ + τ) by ring]
  exact target_power_factor Q _ τ (-σ) (σ + τ) hQ hR ht (add_pos hs ht)

/-- REP-LEM03-T03: The paper's explicit optimal token allocations.
The displayed coefficients are proved coordinatewise so the statement
does not depend on proof arguments of the nonnegative-vector subtype. -/
theorem optimalTokenMix {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ τ : ℝ) (hs : 0 < σ) (ht : 0 < τ)
    (hΨ : HomogeneousInference Ψ σ) (hΦ : HomogeneousInference Φ τ)
    (hΨnonneg : NonnegativeTechnology Ψ) (hΦnonneg : NonnegativeTechnology Φ)
    (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (hcFine : ∀ k, 0 < cFine k)
    (d : TokenVector J) (dFine : TokenVector K)
    (hd : IsInputCostMinimizer Ψ c 1 d)
    (hdFine : IsInputCostMinimizer Φ cFine 1 dFine)
    (Q : ℝ) (hQ : 0 < Q) :
    let e := unitCost Ψ c
    let eFine := unitCost Φ cFine
    let R := inputCostRatio e eFine σ τ
    ∃ x : TokenVector J, ∃ z : TokenVector K,
      IsModelCostMinimizer Ψ Φ c cFine Q x z ∧
      (∀ j, x.val j = (Real.rpow Q (1 / (σ + τ)) *
        Real.rpow R (τ / (σ + τ))) * d.val j) ∧
      (∀ k, z.val k = (Real.rpow Q (1 / (σ + τ)) *
        Real.rpow R (-σ / (σ + τ))) * dFine.val k) := by
  dsimp only
  let e := unitCost Ψ c
  let eFine := unitCost Φ cFine
  have he : 0 < e := by
    change 0 < unitCost Ψ c
    rw [unitCost_eq_expenditure Ψ c d hd]
    exact expenditure_pos_of_output_pos Ψ σ hs hΨ c hc d
      (zero_lt_one.trans_le hd.1)
  have hf : 0 < eFine := by
    change 0 < unitCost Φ cFine
    rw [unitCost_eq_expenditure Φ cFine dFine hdFine]
    exact expenditure_pos_of_output_pos Φ τ ht hΦ cFine hcFine dFine
      (zero_lt_one.trans_le hdFine.1)
  let a := optimalInferenceOutput e eFine σ τ Q
  let b := optimalFineOutput e eFine σ τ Q
  obtain ⟨ha, hb⟩ := optimalOutputs_pos e eFine σ τ Q he hf hs ht hQ
  let x := scaledUnitInput σ a ha.le d
  let z := scaledUnitInput τ b hb.le dFine
  have hx : Ψ x = a :=
    scaledUnitInput_output Ψ σ a hs ha hΨ d
      (unitCostMinimizer_output_eq_one Ψ σ hs hΨ c hc d hd)
  have hz : Φ z = b :=
    scaledUnitInput_output Φ τ b ht hb hΦ dFine
      (unitCostMinimizer_output_eq_one Φ τ ht hΦ cFine hcFine dFine hdFine)
  have hxm := scaledUnitInput_minimizer Ψ σ a hs ha hΨ c hc d hd
  have hzm := scaledUnitInput_minimizer Φ τ b ht hb hΦ cFine hcFine dFine hdFine
  have hxc : expenditure c x = Real.rpow a (1 / σ) * e := by
    calc
      expenditure c x = inputCost Ψ c a := (inputCost_eq_expenditure Ψ c a x hxm).symm
      _ = _ := inputCost_power_pos Ψ σ a hs ha hΨ c hc d hd
  have hzc : expenditure cFine z = Real.rpow b (1 / τ) * eFine := by
    calc
      expenditure cFine z = inputCost Φ cFine b :=
        (inputCost_eq_expenditure Φ cFine b z hzm).symm
      _ = _ := inputCost_power_pos Φ τ b ht hb hΦ cFine hcFine dFine hdFine
  have hm := optimalOutputs_minimizer e eFine σ τ Q he hf hs ht hQ
  refine ⟨x, z, ⟨?_, ?_⟩, ?_, ?_⟩
  · change Ψ x * Φ z = Q
    rw [hx, hz]
    exact hm.2.2.1
  · intro y w hyw
    calc
      modelExpenditure c cFine x z = reducedExpenditure e eFine σ τ a b := by
        unfold modelExpenditure reducedExpenditure
        rw [hxc, hzc]
      _ ≤ reducedExpenditure e eFine σ τ (Ψ y) (Φ w) :=
        hm.2.2.2 (Ψ y) (Φ w) (hΨnonneg y) (hΦnonneg w) hyw
      _ ≤ modelExpenditure c cFine y w :=
        reducedExpenditure_le_modelExpenditure Ψ Φ σ τ hs ht hΨ hΦ c cFine
          hc hcFine d dFine hd hdFine y w (hΨnonneg y) (hΦnonneg w)
  · intro j
    change Real.rpow a (1 / σ) * d.val j =
      (Real.rpow Q (1 / (σ + τ)) *
        Real.rpow (inputCostRatio e eFine σ τ) (τ / (σ + τ))) * d.val j
    exact congrArg (fun r : ℝ => r * d.val j)
      (optimalInferenceOutput_scale e eFine σ τ Q he hf hs ht hQ)
  · intro k
    change Real.rpow b (1 / τ) * dFine.val k =
      (Real.rpow Q (1 / (σ + τ)) *
        Real.rpow (inputCostRatio e eFine σ τ) (-σ / (σ + τ))) * dFine.val k
    exact congrArg (fun r : ℝ => r * dFine.val k)
      (optimalFineOutput_scale e eFine σ τ Q he hf hs ht hQ)

end
end Lemma3Replication
end BBS2026

#print axioms BBS2026.Lemma3Replication.optimalInferenceOutput_scale
#print axioms BBS2026.Lemma3Replication.optimalFineOutput_scale
#print axioms BBS2026.Lemma3Replication.optimalTokenMix
