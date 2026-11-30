import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.EfficientSurplusLemmas

/-!
# BBS2026 — REP-PROP05, step 3: Efficient allocation

Source: Bergemann, Bonatti and Smolin, *Menu Pricing of Large Language
Models*, arXiv:2502.07736v2 (2026), Section 5.1, equations (20)–(23),
Appendix A, p. 38.

Combine the model-specific surplus maximization (22)–(23) with the
single-model cost reduction (21). The aggregate quality index is the
one in Lemma 2, and the model-specific costs are those in Lemma 3.
We prove the result at the reduced quality level, including existence
of a maximizing single-model allocation.

The proof is kept independent of the currently pending Lemma 2
compilation. The aggregate-quality expression is written explicitly;
a separate bridge identifies the objective with the Lemma 2 buyer
payoff. The optimal token budgets are recovered through Lemma 3.

The paper's single-model result is stated as existence of an optimal
single-model choice, since ties can admit other minimizers (notably
when the transformed costs are linear). No uniqueness is claimed.
-/

open scoped BigOperators

namespace BBS2026
namespace Proposition5Replication
noncomputable section

/-- REP-PROP05-D09: The aggregate quality in (20). -/
def aggregateModelQuality {L : ℕ} (σ : ℝ) (q : Fin L → ℝ) : ℝ :=
  (∑ l, q l ^ (1 / σ)) ^ σ

/-- REP-PROP05-D10: Total cost of a vector of model qualities. -/
def totalModelCost {L : ℕ} (δ κ q : Fin L → ℝ) : ℝ :=
  ∑ l, qualityCost (δ l) (κ l) (q l)

/-- REP-PROP05-D11: Total surplus after the Lemmas 2–3 reductions. -/
def totalModelSurplus {L : ℕ} (θ σ : ℝ) (δ κ q : Fin L → ℝ) : ℝ :=
  θ * aggregateModelQuality σ q - totalModelCost δ κ q

/-- REP-PROP05-D12: Surpluses attainable with nonnegative model qualities. -/
def attainableSurpluses {L : ℕ} (θ σ : ℝ) (δ κ : Fin L → ℝ) : Set ℝ :=
  {s | ∃ q : Fin L → ℝ, (∀ l, 0 ≤ q l) ∧ totalModelSurplus θ σ δ κ q = s}

/-- REP-PROP05-A01: Quality and transformed quality are inverse coordinates. -/
theorem transformedQuality_inverse (σ q : ℝ) (hσ : 0 < σ) (hq : 0 ≤ q) :
    (q ^ (1 / σ)) ^ σ = q := by
  rw [← Real.rpow_mul hq,
    show (1 / σ) * σ = 1 by exact div_mul_cancel₀ 1 (ne_of_gt hσ),
    Real.rpow_one]

/-- REP-PROP05-A02: The aggregate transformed quality is the sum
of the individual transformed qualities. -/
theorem aggregateModelQuality_transform {L : ℕ} (σ : ℝ)
    (hσ : 0 < σ) (q : Fin L → ℝ) (hq : ∀ l, 0 ≤ q l) :
    aggregateModelQuality σ q ^ (1 / σ) = ∑ l, q l ^ (1 / σ) := by
  unfold aggregateModelQuality
  have hn : 0 ≤ ∑ l, q l ^ (1 / σ) :=
    Finset.sum_nonneg (fun l _ => Real.rpow_nonneg (hq l) _)
  rw [← Real.rpow_mul hn,
    show σ * (1 / σ) = 1 by field_simp [ne_of_gt hσ],
    Real.rpow_one]

/-- REP-PROP05-A03: The aggregate quality is nonnegative. -/
theorem aggregateModelQuality_nonneg {L : ℕ} (σ : ℝ)
    (q : Fin L → ℝ) (hq : ∀ l, 0 ≤ q l) :
    0 ≤ aggregateModelQuality σ q := by
  unfold aggregateModelQuality
  exact Real.rpow_nonneg
    (Finset.sum_nonneg (fun l _ => Real.rpow_nonneg (hq l) _)) _

/-- REP-PROP05-A04: Rewriting the actual cost sum in transformed coordinates. -/
theorem totalModelCost_eq_transformed {L : ℕ} (σ : ℝ)
    (δ κ q : Fin L → ℝ) (hσ : 0 < σ)
    (hδ : ∀ l, σ ≤ δ l) (hq : ∀ l, 0 ≤ q l) :
    totalModelCost δ κ q =
      totalTransformedCost σ δ κ (fun l => q l ^ (1 / σ)) := by
  unfold totalModelCost totalTransformedCost
  apply Finset.sum_congr rfl
  intro l _
  exact (qualityCost_transformed σ (δ l) (κ l) (q l)
    hσ (hσ.trans_le (hδ l)) (hq l)).symm

/-- REP-PROP05-A05: A one-model quality vector transforms into a vertex. -/
theorem singleModel_transform {L : ℕ} (σ : ℝ) (hσ : 0 < σ)
    (j : Fin L) (Q : ℝ) :
    (fun l => singleModel j Q l ^ (1 / σ)) =
      singleModel j (Q ^ (1 / σ)) := by
  classical
  funext l
  by_cases h : l = j
  · simp [singleModel, h]
  · simp only [singleModel, h, if_false]
    exact Real.zero_rpow (ne_of_gt (one_div_pos.mpr hσ))

/-- REP-PROP05-A06: Single-model usage gives its own quality and cost. -/
theorem singleModel_quality_cost {L : ℕ} (σ : ℝ) (δ κ : Fin L → ℝ)
    (hσ : 0 < σ) (hδ : ∀ l, σ ≤ δ l)
    (j : Fin L) (Q : ℝ) (hQ : 0 ≤ Q) :
    aggregateModelQuality σ (singleModel j Q) = Q ∧
      totalModelCost δ κ (singleModel j Q) = qualityCost (δ j) (κ j) Q := by
  have hn := (singleModel_feasible j Q hQ).1
  constructor
  · unfold aggregateModelQuality
    have hs : (∑ l, singleModel j Q l ^ (1 / σ)) = Q ^ (1 / σ) := by
      change (∑ l, (fun m => singleModel j Q m ^ (1 / σ)) l) = _
      rw [singleModel_transform σ hσ j Q]
      exact (singleModel_feasible j (Q ^ (1 / σ)) (Real.rpow_nonneg hQ _)).2
    rw [hs]
    exact transformedQuality_inverse σ Q hσ hQ
  · rw [totalModelCost_eq_transformed σ δ κ _ hσ hδ hn,
      singleModel_transform σ hσ j Q,
      totalCost_singleModel σ δ κ hσ hδ,
      qualityCost_transformed σ (δ j) (κ j) Q hσ (hσ.trans_le (hδ j)) hQ]

/-- REP-PROP05-A07: Every quality vector is weakly dominated in cost
by a single model producing the same aggregate quality, as in (21). -/
theorem singleModel_dominatesCost {L : ℕ} (hL : 0 < L)
    (σ : ℝ) (δ κ q : Fin L → ℝ) (hσ : 0 < σ)
    (hδ : ∀ l, σ ≤ δ l) (hκ : ∀ l, 0 ≤ κ l)
    (hq : ∀ l, 0 ≤ q l) :
    ∃ j : Fin L,
      qualityCost (δ j) (κ j) (aggregateModelQuality σ q) ≤ totalModelCost δ κ q := by
  let Q := aggregateModelQuality σ q
  have hQ : 0 ≤ Q := aggregateModelQuality_nonneg σ q hq
  obtain ⟨j, _, hm⟩ := equation21 hL σ δ κ hσ hδ hκ Q hQ
  refine ⟨j, ?_⟩
  apply hm.2
  refine ⟨fun l => q l ^ (1 / σ), fun l => Real.rpow_nonneg (hq l) _, ?_, ?_⟩
  · exact (aggregateModelQuality_transform σ hσ q hq).symm
  · exact (totalModelCost_eq_transformed σ δ κ q hσ hδ hq).symm

/-- REP-PROP05-A08: The efficient surplus of the best model is an
upper bound on the surplus of every multi-model allocation. -/
theorem efficientModel_dominates {L : ℕ} (hL : 0 < L)
    (θ σ : ℝ) (δ κ q : Fin L → ℝ)
    (hθ : 0 ≤ θ) (hσ : 0 < σ)
    (hδ : ∀ l, σ ≤ δ l) (hδ1 : ∀ l, δ l < 1)
    (hκ : ∀ l, 0 < κ l) (hq : ∀ l, 0 ≤ q l)
    (j : Fin L) (hj : ∀ l, efficientSurplus θ (δ l) (κ l) ≤
      efficientSurplus θ (δ j) (κ j)) :
    totalModelSurplus θ σ δ κ q ≤ efficientSurplus θ (δ j) (κ j) := by
  let Q := aggregateModelQuality σ q
  obtain ⟨m, hm⟩ := singleModel_dominatesCost hL σ δ κ q
    hσ hδ (fun l => (hκ l).le) hq
  have hQ : 0 ≤ Q := aggregateModelQuality_nonneg σ q hq
  calc
    totalModelSurplus θ σ δ κ q ≤ modelSurplus θ (δ m) (κ m) Q := by
      unfold totalModelSurplus modelSurplus
      exact sub_le_sub_left hm _
    _ ≤ modelSurplus θ (δ m) (κ m) (efficientQuality θ (δ m) (κ m)) :=
      efficientQuality_maximizes θ (δ m) (κ m) Q hθ
        (hσ.trans_le (hδ m)) (hδ1 m) (hκ m) hQ
    _ = efficientSurplus θ (δ m) (κ m) :=
      efficientQuality_surplus θ (δ m) (κ m) hθ
        (hσ.trans_le (hδ m)) (hδ1 m) (hκ m)
    _ ≤ efficientSurplus θ (δ j) (κ j) := hj m

/-- BBS2026-PROP05: Equations (22)–(23) and attainment.
Choose a model maximizing the published efficient-surplus expression.
Allocating its published quality to that model alone attains the
greatest feasible total surplus. -/
theorem proposition5 {L : ℕ} (hL : 0 < L)
    (θ σ : ℝ) (δ κ : Fin L → ℝ)
    (hθ : 0 ≤ θ) (hσ : 0 < σ)
    (hδ : ∀ l, σ ≤ δ l) (hδ1 : ∀ l, δ l < 1)
    (hκ : ∀ l, 0 < κ l) :
    ∃ j : Fin L,
      (∀ l, efficientSurplus θ (δ l) (κ l) ≤ efficientSurplus θ (δ j) (κ j)) ∧
      (∀ l, 0 ≤ singleModel j (efficientQuality θ (δ j) (κ j)) l) ∧
      aggregateModelQuality σ (singleModel j (efficientQuality θ (δ j) (κ j))) =
        efficientQuality θ (δ j) (κ j) ∧
      totalModelSurplus θ σ δ κ (singleModel j (efficientQuality θ (δ j) (κ j))) =
        efficientSurplus θ (δ j) (κ j) ∧
      IsGreatest (attainableSurpluses θ σ δ κ) (efficientSurplus θ (δ j) (κ j)) := by
  obtain ⟨j, hj⟩ := exists_efficientModel hL θ δ κ
  let Q := efficientQuality θ (δ j) (κ j)
  have hQ : 0 ≤ Q := Real.rpow_nonneg
    (div_nonneg (mul_nonneg hθ (hσ.trans_le (hδ j)).le) (hκ j).le) _
  have hn := (singleModel_feasible j Q hQ).1
  obtain ⟨hqual, hcost⟩ := singleModel_quality_cost σ δ κ hσ hδ j Q hQ
  have hsurp : totalModelSurplus θ σ δ κ (singleModel j Q) =
      efficientSurplus θ (δ j) (κ j) := by
    unfold totalModelSurplus
    rw [hqual, hcost]
    exact efficientQuality_surplus θ (δ j) (κ j) hθ
      (hσ.trans_le (hδ j)) (hδ1 j) (hκ j)
  refine ⟨j, hj, hn, hqual, hsurp, ?_, ?_⟩
  · exact ⟨singleModel j Q, hn, hsurp⟩
  · intro s hs
    obtain ⟨q, hq, rfl⟩ := hs
    exact efficientModel_dominates hL θ σ δ κ q hθ hσ hδ hδ1 hκ hq j hj

end
end Proposition5Replication
end BBS2026

#print axioms BBS2026.Proposition5Replication.transformedQuality_inverse
#print axioms BBS2026.Proposition5Replication.aggregateModelQuality_transform
#print axioms BBS2026.Proposition5Replication.aggregateModelQuality_nonneg
#print axioms BBS2026.Proposition5Replication.totalModelCost_eq_transformed
#print axioms BBS2026.Proposition5Replication.singleModel_transform
#print axioms BBS2026.Proposition5Replication.singleModel_quality_cost
#print axioms BBS2026.Proposition5Replication.singleModel_dominatesCost
#print axioms BBS2026.Proposition5Replication.efficientModel_dominates
#print axioms BBS2026.Proposition5Replication.proposition5
