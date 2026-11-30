import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.UnitCostScalingLemmas

/-!
# BBS2026 — REP-LEM03, step 3: Reduced cost minimization

Source: Bergemann, Bonatti and Smolin, *Menu Pricing of Large Language
Models*, arXiv:2502.07736v2 (2026), Appendix A, proof of Lemma 3,
p. 37 (PDF page 38), the displayed minimization over Ψ₀ and Φ₀.

The authors use the separate unit-output cost indices e and eFine to
replace token-vector choice with two scalar productivity targets a,b:
  min e * a^(1/σ) + eFine * b^(1/τ), subject to a*b = Q.

We prove both directions of the reduction, equality of the infima,
and transport of a reduced minimizer to a token-bundle minimizer.
The next module will solve the scalar minimization and exhibit attainment.

This is the positive-degree case of the authors' proof (σ,τ > 0).
Unit-cost attainment comes from step 1, with its documented technical
hypotheses; we take those minimizers as arguments here. Nonnegative
technology outputs make the scalar feasibility restriction explicit.
No reliance on the alternative joint-scaling proof. No strict concavity,
differentiability or additional compactness assumption is used here.
The zero-degree fine-tuning case remains separate.
-/

namespace BBS2026
namespace Lemma3Replication
noncomputable section

/-- REP-LEM03-D08: Total expenditure of a token bundle. -/
def modelExpenditure {J K : ℕ} (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (x : TokenVector J) (z : TokenVector K) : ℝ :=
  expenditure c x + expenditure cFine z

/-- REP-LEM03-D09: Authors' reduced expenditure in productivity targets. -/
def reducedExpenditure (e eFine σ τ a b : ℝ) : ℝ :=
  Real.rpow a (1 / σ) * e + Real.rpow b (1 / τ) * eFine

/-- REP-LEM03-D10: Attainable costs in the original production problem. -/
def modelCostSet {J K : ℕ} (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K) (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (Q : ℝ) : Set ℝ :=
  {v | ∃ x : TokenVector J, ∃ z : TokenVector K,
    gain Ψ Φ x z = Q ∧ modelExpenditure c cFine x z = v}

/-- REP-LEM03-D11: Attainable costs in the authors' reduced problem. -/
def reducedCostSet (e eFine σ τ Q : ℝ) : Set ℝ :=
  {v | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a * b = Q ∧
    reducedExpenditure e eFine σ τ a b = v}

/-- REP-LEM03-D12: Cost before reduction (an infimum until attainment). -/
def modelCost {J K : ℕ} (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K) (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (Q : ℝ) : ℝ :=
  sInf (modelCostSet Ψ Φ c cFine Q)

/-- REP-LEM03-D13: Cost after reduction. -/
def reducedCost (e eFine σ τ Q : ℝ) : ℝ :=
  sInf (reducedCostSet e eFine σ τ Q)

/-- REP-LEM03-D14: A minimizer of the original token-bundle problem. -/
def IsModelCostMinimizer {J K : ℕ} (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K) (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (Q : ℝ) (x : TokenVector J) (z : TokenVector K) : Prop :=
  gain Ψ Φ x z = Q ∧
    ∀ y : TokenVector J, ∀ w : TokenVector K,
      gain Ψ Φ y w = Q →
        modelExpenditure c cFine x z ≤ modelExpenditure c cFine y w

/-- REP-LEM03-D15: A minimizer of the authors' scalar problem. -/
def IsReducedCostMinimizer (e eFine σ τ Q a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a * b = Q ∧
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u * v = Q →
      reducedExpenditure e eFine σ τ a b ≤
        reducedExpenditure e eFine σ τ u v

/-- REP-LEM03-R01: For any nonnegative target, a least-cost input
attains the exact target and the authors' separate cost formula. -/
theorem exists_exactInput_minimizer {n : ℕ} (F : TokenVector n → ℝ)
    (s q : ℝ) (hs : 0 < s) (hq : 0 ≤ q)
    (hhom : HomogeneousInference F s) (c : Fin n → ℝ)
    (hc : ∀ j, 0 < c j) (d : TokenVector n)
    (hd : IsInputCostMinimizer F c 1 d) :
    ∃ x : TokenVector n, F x = q ∧ IsInputCostMinimizer F c q x ∧
      expenditure c x = Real.rpow q (1 / s) * unitCost F c := by
  have hw : ∃ x : TokenVector n, F x = q ∧ IsInputCostMinimizer F c q x := by
    rcases eq_or_lt_of_le hq with hzero | hpos
    · subst q
      exact ⟨zeroTokens n, inference_zero_of_homogeneity F s hs hhom,
        zeroTarget_minimizer F s hs hhom c (fun j => (hc j).le)⟩
    · exact ⟨scaledUnitInput s q hpos.le d,
        scaledUnitInput_output F s q hs hpos hhom d
          (unitCostMinimizer_output_eq_one F s hs hhom c hc d hd),
        scaledUnitInput_minimizer F s q hs hpos hhom c hc d hd⟩
  obtain ⟨x, hx, hm⟩ := hw
  refine ⟨x, hx, hm, ?_⟩
  calc
    expenditure c x = inputCost F c q := (inputCost_eq_expenditure F c q x hm).symm
    _ = Real.rpow q (1 / s) * unitCost F c :=
      inputCost_power F s q hs hq hhom c hc d hd

/-- REP-LEM03-R02: Separate power cost is a lower bound for any input
vector producing a nonnegative amount. -/
theorem inputPower_le_expenditure {n : ℕ} (F : TokenVector n → ℝ)
    (s : ℝ) (hs : 0 < s) (hhom : HomogeneousInference F s)
    (c : Fin n → ℝ) (hc : ∀ j, 0 < c j) (d : TokenVector n)
    (hd : IsInputCostMinimizer F c 1 d) (y : TokenVector n)
    (hy : 0 ≤ F y) :
    Real.rpow (F y) (1 / s) * unitCost F c ≤ expenditure c y := by
  obtain ⟨x, _, hm, hcost⟩ :=
    exists_exactInput_minimizer F s (F y) hs hy hhom c hc d hd
  rw [← hcost]
  exact hm.2 y (le_refl _)

/-- REP-LEM03-R03: Project any token bundle to its productivity targets.
The reduced expenditure is no greater than the original expenditure. -/
theorem reducedExpenditure_le_modelExpenditure {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ)
    (hΨ : HomogeneousInference Ψ σ) (hΦ : HomogeneousInference Φ τ)
    (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (hcFine : ∀ k, 0 < cFine k)
    (d : TokenVector J) (dFine : TokenVector K)
    (hd : IsInputCostMinimizer Ψ c 1 d)
    (hdFine : IsInputCostMinimizer Φ cFine 1 dFine)
    (x : TokenVector J) (z : TokenVector K)
    (hx : 0 ≤ Ψ x) (hz : 0 ≤ Φ z) :
    reducedExpenditure (unitCost Ψ c) (unitCost Φ cFine) σ τ (Ψ x) (Φ z) ≤
      modelExpenditure c cFine x z := by
  unfold reducedExpenditure modelExpenditure
  exact add_le_add (inputPower_le_expenditure Ψ σ hσ hΨ c hc d hd x hx)
    (inputPower_le_expenditure Φ τ hτ hΦ cFine hcFine dFine hdFine z hz)

/-- REP-LEM03-R04: Lift any nonnegative productivity pair to a bundle
of exactly the reduced expenditure, preserving the quality a*b. -/
theorem exists_bundle_of_reducedPair {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ)
    (hΨ : HomogeneousInference Ψ σ) (hΦ : HomogeneousInference Φ τ)
    (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (hcFine : ∀ k, 0 < cFine k)
    (d : TokenVector J) (dFine : TokenVector K)
    (hd : IsInputCostMinimizer Ψ c 1 d)
    (hdFine : IsInputCostMinimizer Φ cFine 1 dFine)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ x : TokenVector J, ∃ z : TokenVector K,
      Ψ x = a ∧ Φ z = b ∧ gain Ψ Φ x z = a * b ∧
      modelExpenditure c cFine x z =
        reducedExpenditure (unitCost Ψ c) (unitCost Φ cFine) σ τ a b := by
  obtain ⟨x, hx, _, hxc⟩ := exists_exactInput_minimizer Ψ σ a hσ ha hΨ c hc d hd
  obtain ⟨z, hz, _, hzc⟩ :=
    exists_exactInput_minimizer Φ τ b hτ hb hΦ cFine hcFine dFine hdFine
  refine ⟨x, z, hx, hz, ?_, ?_⟩
  · change Ψ x * Φ z = a * b
    rw [hx, hz]
  · unfold modelExpenditure reducedExpenditure
    rw [hxc, hzc]

/-- REP-LEM03-R05: The authors' reduced and original cost infima agree.
This equality does not assume attainment of the reduced minimum. -/
theorem modelCost_eq_reducedCost {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ)
    (hΨ : HomogeneousInference Ψ σ) (hΦ : HomogeneousInference Φ τ)
    (hΨnonneg : NonnegativeTechnology Ψ) (hΦnonneg : NonnegativeTechnology Φ)
    (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (hcFine : ∀ k, 0 < cFine k)
    (d : TokenVector J) (dFine : TokenVector K)
    (hd : IsInputCostMinimizer Ψ c 1 d)
    (hdFine : IsInputCostMinimizer Φ cFine 1 dFine)
    (Q : ℝ) (hQ : 0 ≤ Q) :
    modelCost Ψ Φ c cFine Q =
      reducedCost (unitCost Ψ c) (unitCost Φ cFine) σ τ Q := by
  let e := unitCost Ψ c
  let eFine := unitCost Φ cFine
  have he : 0 ≤ e := by
    change 0 ≤ unitCost Ψ c
    rw [unitCost_eq_expenditure Ψ c d hd]
    exact expenditure_nonneg c (fun j => (hc j).le) d
  have heFine : 0 ≤ eFine := by
    change 0 ≤ unitCost Φ cFine
    rw [unitCost_eq_expenditure Φ cFine dFine hdFine]
    exact expenditure_nonneg cFine (fun k => (hcFine k).le) dFine
  have hmodelBdd : BddBelow (modelCostSet Ψ Φ c cFine Q) := by
    refine ⟨0, ?_⟩
    intro v hv
    obtain ⟨x, z, _, hv⟩ := hv
    rw [← hv]
    exact add_nonneg (expenditure_nonneg c (fun j => (hc j).le) x)
      (expenditure_nonneg cFine (fun k => (hcFine k).le) z)
  have hredBdd : BddBelow (reducedCostSet e eFine σ τ Q) := by
    refine ⟨0, ?_⟩
    intro v hv
    obtain ⟨a, b, ha, hb, _, hv⟩ := hv
    rw [← hv]
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg ha _) he)
      (mul_nonneg (Real.rpow_nonneg hb _) heFine)
  have hredNE : (reducedCostSet e eFine σ τ Q).Nonempty := by
    exact ⟨reducedExpenditure e eFine σ τ Q 1, Q, 1, hQ, zero_le_one,
      mul_one Q, rfl⟩
  have hlift (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    exists_bundle_of_reducedPair Ψ Φ σ τ hσ hτ hΨ hΦ c cFine hc hcFine
      d dFine hd hdFine a b ha hb
  have hmodelNE : (modelCostSet Ψ Φ c cFine Q).Nonempty := by
    obtain ⟨x, z, _, _, hgain, hcost⟩ := hlift Q 1 hQ zero_le_one
    refine ⟨modelExpenditure c cFine x z, x, z, ?_, rfl⟩
    simpa only [mul_one] using hgain
  change sInf (modelCostSet Ψ Φ c cFine Q) =
    sInf (reducedCostSet e eFine σ τ Q)
  apply le_antisymm
  · apply le_csInf hredNE
    intro v hv
    obtain ⟨a, b, ha, hb, hab, hv⟩ := hv
    obtain ⟨x, z, _, _, hgain, hcost⟩ := hlift a b ha hb
    exact csInf_le hmodelBdd ⟨x, z, hgain.trans hab, hcost.trans hv⟩
  · apply le_csInf hmodelNE
    intro v hv
    obtain ⟨x, z, hgain, hv⟩ := hv
    have hredMem : reducedExpenditure e eFine σ τ (Ψ x) (Φ z) ∈
        reducedCostSet e eFine σ τ Q := by
      exact ⟨Ψ x, Φ z, hΨnonneg x, hΦnonneg z, hgain, rfl⟩
    calc
      sInf (reducedCostSet e eFine σ τ Q) ≤
          reducedExpenditure e eFine σ τ (Ψ x) (Φ z) := csInf_le hredBdd hredMem
      _ ≤ modelExpenditure c cFine x z :=
        reducedExpenditure_le_modelExpenditure Ψ Φ σ τ hσ hτ hΨ hΦ c cFine
          hc hcFine d dFine hd hdFine x z (hΨnonneg x) (hΦnonneg z)
      _ = v := hv

/-- REP-LEM03-R06: Lift a reduced minimizer to an original minimizer.
The next step of the paper constructs this reduced minimizer explicitly. -/
theorem exists_modelMinimizer_of_reducedMinimizer {J K : ℕ}
    (Ψ : InferenceTechnology J) (Φ : FineTuningTechnology K)
    (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ)
    (hΨ : HomogeneousInference Ψ σ) (hΦ : HomogeneousInference Φ τ)
    (hΨnonneg : NonnegativeTechnology Ψ) (hΦnonneg : NonnegativeTechnology Φ)
    (c : Fin J → ℝ) (cFine : Fin K → ℝ)
    (hc : ∀ j, 0 < c j) (hcFine : ∀ k, 0 < cFine k)
    (d : TokenVector J) (dFine : TokenVector K)
    (hd : IsInputCostMinimizer Ψ c 1 d)
    (hdFine : IsInputCostMinimizer Φ cFine 1 dFine)
    (Q a b : ℝ)
    (hm : IsReducedCostMinimizer (unitCost Ψ c) (unitCost Φ cFine) σ τ Q a b) :
    ∃ x : TokenVector J, ∃ z : TokenVector K,
      Ψ x = a ∧ Φ z = b ∧ IsModelCostMinimizer Ψ Φ c cFine Q x z ∧
      modelExpenditure c cFine x z =
        reducedExpenditure (unitCost Ψ c) (unitCost Φ cFine) σ τ a b := by
  obtain ⟨ha, hb, hab, hmin⟩ := hm
  obtain ⟨x, z, hx, hz, hgain, hcost⟩ :=
    exists_bundle_of_reducedPair Ψ Φ σ τ hσ hτ hΨ hΦ c cFine hc hcFine
      d dFine hd hdFine a b ha hb
  refine ⟨x, z, hx, hz, ⟨hgain.trans hab, ?_⟩, hcost⟩
  intro y w hyw
  calc
    modelExpenditure c cFine x z = _ := hcost
    _ ≤ reducedExpenditure (unitCost Ψ c) (unitCost Φ cFine) σ τ (Ψ y) (Φ w) :=
      hmin (Ψ y) (Φ w) (hΨnonneg y) (hΦnonneg w) hyw
    _ ≤ modelExpenditure c cFine y w :=
      reducedExpenditure_le_modelExpenditure Ψ Φ σ τ hσ hτ hΨ hΦ c cFine
        hc hcFine d dFine hd hdFine y w (hΨnonneg y) (hΦnonneg w)

/-- REP-LEM03-R07: A reduced minimizer realizes its infimum. -/
theorem reducedCost_eq_expenditure (e eFine σ τ Q a b : ℝ)
    (hm : IsReducedCostMinimizer e eFine σ τ Q a b) :
    reducedCost e eFine σ τ Q = reducedExpenditure e eFine σ τ a b := by
  obtain ⟨ha, hb, hab, hmin⟩ := hm
  have hleast : IsLeast (reducedCostSet e eFine σ τ Q)
      (reducedExpenditure e eFine σ τ a b) := by
    constructor
    · exact ⟨a, b, ha, hb, hab, rfl⟩
    · intro v hv
      obtain ⟨u, w, hu, hw, huw, hcost⟩ := hv
      exact (hmin u w hu hw huw).trans_eq hcost
  unfold reducedCost
  exact hleast.csInf_eq

end
end Lemma3Replication
end BBS2026

#print axioms BBS2026.Lemma3Replication.exists_exactInput_minimizer
#print axioms BBS2026.Lemma3Replication.inputPower_le_expenditure
#print axioms BBS2026.Lemma3Replication.reducedExpenditure_le_modelExpenditure
#print axioms BBS2026.Lemma3Replication.exists_bundle_of_reducedPair
#print axioms BBS2026.Lemma3Replication.modelCost_eq_reducedCost
#print axioms BBS2026.Lemma3Replication.exists_modelMinimizer_of_reducedMinimizer
#print axioms BBS2026.Lemma3Replication.reducedCost_eq_expenditure
