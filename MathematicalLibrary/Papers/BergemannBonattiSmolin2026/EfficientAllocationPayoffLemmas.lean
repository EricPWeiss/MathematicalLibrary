import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.EfficientAllocationTheorem
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.MultiModelPayoffTheorem

/-!
# BBS2026 — REP-PROP05, step 4: Link to the buyer payoff

Source: arXiv:2502.07736v2, Section 5.1, equations (20)–(23).
Identify the reduced objective with the Lemma 2 payoff and the sum
of the model-specific power costs furnished by Lemma 3.

This bridge depends on the Lemma 2 partition-payoff theorem. Its
documented zero-mass exact-budget interpretation limitation is
inherited, not resolved by the reduced objective identity.
-/

open scoped BigOperators

namespace BBS2026
namespace Proposition5Replication
noncomputable section

/-- REP-PROP05-L01: The aggregate quality index is exactly the
one appearing in the Lemma 2 buyer payoff. -/
theorem aggregateModelQuality_eq_lemma2 {L : ℕ} (σ : ℝ) (q : Fin L → ℝ) :
    aggregateModelQuality σ q =
      Lemma2Replication.qualityMoment σ q ^ σ := by
  rfl

/-- REP-PROP05-L02: The reduced objective has the published
buyer-optimal payoff minus the model-specific costs. -/
theorem totalModelSurplus_eq_buyerPayoff {L : ℕ} (w : BuyerType)
    (σ : ℝ) (hσ : ValidSigma σ) (hw : MeasurableBuyer w)
    (hL : 0 < L) (δ κ q : Fin L → ℝ) (hq : ∀ l, 0 ≤ q l) :
    totalModelSurplus (aggregateType w σ) σ δ κ q =
      Lemma2Replication.multiModelPayoff w σ q - totalModelCost δ κ q := by
  rw [Lemma2Replication.lemma2 w σ hσ hw hL q hq]
  rfl

/-- REP-PROP05-L03: A collection of model cost identities supplied
by Lemma 3 identifies the total cost term. The assumptions below
are those identities, not new production assumptions. -/
theorem totalModelCost_eq_tokenCosts {L J K : ℕ}
    (Ψ : Fin L → InferenceTechnology J) (Φ : Fin L → FineTuningTechnology K)
    (c : Fin L → Fin J → ℝ) (cFine : Fin L → Fin K → ℝ)
    (δ κ q : Fin L → ℝ)
    (hcost : ∀ l, Lemma3Replication.modelCost (Ψ l) (Φ l) (c l) (cFine l) (q l) =
      qualityCost (δ l) (κ l) (q l)) :
    totalModelCost δ κ q =
      ∑ l, Lemma3Replication.modelCost (Ψ l) (Φ l) (c l) (cFine l) (q l) := by
  unfold totalModelCost
  apply Finset.sum_congr rfl
  intro l _
  exact (hcost l).symm

end
end Proposition5Replication
end BBS2026

#print axioms BBS2026.Proposition5Replication.aggregateModelQuality_eq_lemma2
#print axioms BBS2026.Proposition5Replication.totalModelSurplus_eq_buyerPayoff
#print axioms BBS2026.Proposition5Replication.totalModelCost_eq_tokenCosts
