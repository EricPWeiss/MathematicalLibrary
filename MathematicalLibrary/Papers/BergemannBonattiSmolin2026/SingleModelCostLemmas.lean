import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.ModelCostTheorem
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Max

/-!
# BBS2026 — REP-PROP05, step 1: Single-model cost minimization

Source: Bergemann, Bonatti and Smolin, *Menu Pricing of Large Language
Models*, arXiv:2502.07736v2 (2026), Section 5.1, equation (21), p. 16,
and Appendix A, p. 38, proof of Proposition 5.

Write δ_l = σ + σ̂_l. By Lemma 3 the model-specific cost is
κ_l Q_l^(1/δ_l). The paper minimizes the sum of these costs subject
to sum_l Q_l^(1/σ) = Q^(1/σ). In the transformed quality variable
v_l = Q_l^(1/σ), the cost exponent is σ/δ_l ≤ 1. The concavity
argument in the paper means a minimum is attained at a simplex vertex.

We give the explicit chord inequality at the two endpoints 0 and
V = sum_l v_l; summing the inequalities proves that a cheapest
vertex is a global minimum. This is the omitted elementary
sufficiency argument for (21), not an alternative economic model.

Nonnegative fine-tuning returns are explicit in σ ≤ δ_l. This covers
the positive-degree and constant fine-tuning cases of Lemma 3.
When the exponents are linear and costs tie, a vertex is optimal,
but the argument does not imply every minimizer is a vertex.
We report this distinction rather than assert false uniqueness.

This module depends only on the already compiled cost primitives.
The Lemma 2 payoff-to-aggregate-quality link is assembled separately.
-/

open scoped BigOperators

namespace BBS2026
namespace Proposition5Replication
noncomputable section

/-- REP-PROP05-D01: Model-specific cost from Lemma 3. -/
def qualityCost (δ κ q : ℝ) : ℝ := κ * q ^ (1 / δ)

/-- REP-PROP05-D02: The cost in the variable v = Q^(1/σ). -/
def transformedQualityCost (σ δ κ v : ℝ) : ℝ := κ * v ^ (σ / δ)

/-- REP-PROP05-D03: Total cost of transformed model qualities. -/
def totalTransformedCost {L : ℕ} (σ : ℝ) (δ κ v : Fin L → ℝ) : ℝ :=
  ∑ l, transformedQualityCost σ (δ l) (κ l) (v l)

/-- REP-PROP05-D04: A single-model allocation of transformed quality. -/
def singleModel {L : ℕ} (j : Fin L) (V : ℝ) : Fin L → ℝ :=
  fun l => if l = j then V else 0

/-- REP-PROP05-D05: Attainable costs in the paper's transformed
cost-minimization problem, prior to proving attainment. -/
def attainableTransformedCosts {L : ℕ} (σ : ℝ) (δ κ : Fin L → ℝ)
    (V : ℝ) : Set ℝ :=
  {c | ∃ v : Fin L → ℝ, (∀ l, 0 ≤ v l) ∧ (∑ l, v l) = V ∧
    totalTransformedCost σ δ κ v = c}

/-- REP-PROP05-C01: Changing variables in the Lemma 3 cost function. -/
theorem qualityCost_transformed (σ δ κ q : ℝ) (hσ : 0 < σ)
    (hδ : 0 < δ) (hq : 0 ≤ q) :
    transformedQualityCost σ δ κ (q ^ (1 / σ)) = qualityCost δ κ q := by
  unfold transformedQualityCost qualityCost
  rw [← Real.rpow_mul hq,
    show (1 / σ) * (σ / δ) = 1 / δ by
      field_simp [ne_of_gt hσ, ne_of_gt hδ]]

/-- REP-PROP05-C02: The transformed cost vanishes at zero. -/
theorem transformedCost_zero (σ δ κ : ℝ) (hσ : 0 < σ) (hδ : 0 < δ) :
    transformedQualityCost σ δ κ 0 = 0 := by
  unfold transformedQualityCost
  rw [Real.zero_rpow (ne_of_gt (div_pos hσ hδ)), mul_zero]

/-- REP-PROP05-C03: The concavity chord bound used in the paper's
simplex-vertex argument. It includes the linear case σ = δ. -/
theorem transformedCost_chord (σ δ κ v V : ℝ)
    (hσ : 0 < σ) (hδ : σ ≤ δ) (hκ : 0 ≤ κ)
    (hv : 0 ≤ v) (hvV : v ≤ V) (hV : 0 < V) :
    (v / V) * transformedQualityCost σ δ κ V ≤
      transformedQualityCost σ δ κ v := by
  have hd : 0 < δ := hσ.trans_le hδ
  have hp : σ / δ ≤ 1 := (div_le_iff₀ hd).2 (by simpa using hδ)
  have hr : 0 ≤ v / V := div_nonneg hv hV.le
  have hr1 : v / V ≤ 1 := (div_le_iff₀ hV).2 (by simpa using hvV)
  have h := Real.self_le_rpow_of_le_one hr hr1 hp
  have hmul := mul_le_mul_of_nonneg_right h
    (mul_nonneg hκ (Real.rpow_nonneg hV.le (σ / δ)))
  unfold transformedQualityCost
  calc
    (v / V) * (κ * V ^ (σ / δ)) ≤
        (v / V) ^ (σ / δ) * (κ * V ^ (σ / δ)) := hmul
    _ = κ * v ^ (σ / δ) := by
      rw [Real.div_rpow hv hV.le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hV (σ / δ))] <;> ring

/-- REP-PROP05-C04: A vertex is a feasible split of the given total. -/
theorem singleModel_feasible {L : ℕ} (j : Fin L) (V : ℝ) (hV : 0 ≤ V) :
    (∀ l, 0 ≤ singleModel j V l) ∧ (∑ l, singleModel j V l) = V := by
  classical
  constructor
  · intro l
    unfold singleModel
    split
    · exact hV
    · exact le_refl 0
  · simp [singleModel]

/-- REP-PROP05-C05: The total cost at a vertex equals its model cost. -/
theorem totalCost_singleModel {L : ℕ} (σ : ℝ) (δ κ : Fin L → ℝ)
    (hσ : 0 < σ) (hδ : ∀ l, σ ≤ δ l) (j : Fin L) (V : ℝ) :
    totalTransformedCost σ δ κ (singleModel j V) =
      transformedQualityCost σ (δ j) (κ j) V := by
  classical
  unfold totalTransformedCost
  have heq : ∀ l, transformedQualityCost σ (δ l) (κ l) (singleModel j V l) =
      if l = j then transformedQualityCost σ (δ j) (κ j) V else 0 := by
    intro l
    by_cases h : l = j
    · subst l
      simp [singleModel]
    · simp [singleModel, h, transformedCost_zero σ (δ l) (κ l)
        hσ (hσ.trans_le (hδ l))]
  simp_rw [heq]
  simp

/-- REP-PROP05-C06: A finite collection of models contains a cheapest
model at each transformed aggregate quality. -/
theorem exists_cheapestModel {L : ℕ} (hL : 0 < L)
    (σ : ℝ) (δ κ : Fin L → ℝ) (V : ℝ) :
    ∃ j : Fin L, ∀ l, transformedQualityCost σ (δ j) (κ j) V ≤
      transformedQualityCost σ (δ l) (κ l) V := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun l : Fin L => transformedQualityCost σ (δ l) (κ l) V)
    (show (Finset.univ : Finset (Fin L)).Nonempty from
      ⟨⟨0, hL⟩, Finset.mem_univ _⟩)
  exact ⟨j, fun l => hj l (Finset.mem_univ _)⟩

/-- REP-PROP05-C07: A cheapest vertex weakly dominates every
nonnegative split with the same aggregate transformed quality. -/
theorem cheapestModel_cost_le {L : ℕ} (σ : ℝ) (δ κ v : Fin L → ℝ)
    (hσ : 0 < σ) (hδ : ∀ l, σ ≤ δ l) (hκ : ∀ l, 0 ≤ κ l)
    (hv : ∀ l, 0 ≤ v l) (j : Fin L) (V : ℝ)
    (hV : 0 ≤ V) (hsum : (∑ l, v l) = V)
    (hj : ∀ l, transformedQualityCost σ (δ j) (κ j) V ≤
      transformedQualityCost σ (δ l) (κ l) V) :
    transformedQualityCost σ (δ j) (κ j) V ≤ totalTransformedCost σ δ κ v := by
  classical
  rcases eq_or_lt_of_le hV with hzero | hpos
  · subst V
    rw [transformedCost_zero σ (δ j) (κ j) hσ (hσ.trans_le (hδ j))]
    unfold totalTransformedCost transformedQualityCost
    exact Finset.sum_nonneg (fun l _ =>
      mul_nonneg (hκ l) (Real.rpow_nonneg (hv l) _))
  · let c := transformedQualityCost σ (δ j) (κ j) V
    have hbound (l : Fin L) : v l / V * c ≤
        transformedQualityCost σ (δ l) (κ l) (v l) := by
      have hvV : v l ≤ V := by
        rw [← hsum]
        exact Finset.single_le_sum (fun k _ => hv k) (Finset.mem_univ l)
      calc
        v l / V * c ≤ v l / V * transformedQualityCost σ (δ l) (κ l) V :=
          mul_le_mul_of_nonneg_left (hj l) (div_nonneg (hv l) hpos.le)
        _ ≤ _ := transformedCost_chord σ (δ l) (κ l) (v l) V
          hσ (hδ l) (hκ l) (hv l) hvV hpos
    change c ≤ _
    calc
      c = ∑ l, v l / V * c := by
        rw [← Finset.sum_mul, ← Finset.sum_div, hsum,
          div_self (ne_of_gt hpos), one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun l _ => hbound l)

/-- REP-PROP05-C08: Equation (21), with attainment.
The minimum of the multi-model problem is a single-model cost. -/
theorem equation21_transformed {L : ℕ} (hL : 0 < L)
    (σ : ℝ) (δ κ : Fin L → ℝ) (hσ : 0 < σ)
    (hδ : ∀ l, σ ≤ δ l) (hκ : ∀ l, 0 ≤ κ l)
    (V : ℝ) (hV : 0 ≤ V) :
    ∃ j : Fin L,
      (∀ l, transformedQualityCost σ (δ j) (κ j) V ≤
        transformedQualityCost σ (δ l) (κ l) V) ∧
      IsLeast (attainableTransformedCosts σ δ κ V)
        (transformedQualityCost σ (δ j) (κ j) V) := by
  obtain ⟨j, hj⟩ := exists_cheapestModel hL σ δ κ V
  refine ⟨j, hj, ?_, ?_⟩
  · obtain ⟨hn, hs⟩ := singleModel_feasible j V hV
    exact ⟨singleModel j V, hn, hs, totalCost_singleModel σ δ κ hσ hδ j V⟩
  · intro c hc
    obtain ⟨v, hv, hs, hc⟩ := hc
    exact (cheapestModel_cost_le σ δ κ v hσ hδ hκ hv j V hV hs hj).trans_eq hc

/-- REP-PROP05-C09: Equation (21) in the original aggregate quality Q. -/
theorem equation21 {L : ℕ} (hL : 0 < L)
    (σ : ℝ) (δ κ : Fin L → ℝ) (hσ : 0 < σ)
    (hδ : ∀ l, σ ≤ δ l) (hκ : ∀ l, 0 ≤ κ l)
    (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ j : Fin L, (∀ l, qualityCost (δ j) (κ j) Q ≤ qualityCost (δ l) (κ l) Q) ∧
      IsLeast (attainableTransformedCosts σ δ κ (Q ^ (1 / σ)))
        (qualityCost (δ j) (κ j) Q) := by
  obtain ⟨j, hj, hm⟩ := equation21_transformed hL σ δ κ hσ hδ hκ
    (Q ^ (1 / σ)) (Real.rpow_nonneg hQ _)
  have heq (l : Fin L) := qualityCost_transformed σ (δ l) (κ l) Q
    hσ (hσ.trans_le (hδ l)) hQ
  rw [heq j] at hm
  refine ⟨j, ?_, hm⟩
  intro l
  have h := hj l
  rw [heq j, heq l] at h
  exact h

end
end Proposition5Replication
end BBS2026

#print axioms BBS2026.Proposition5Replication.qualityCost_transformed
#print axioms BBS2026.Proposition5Replication.transformedCost_zero
#print axioms BBS2026.Proposition5Replication.transformedCost_chord
#print axioms BBS2026.Proposition5Replication.singleModel_feasible
#print axioms BBS2026.Proposition5Replication.totalCost_singleModel
#print axioms BBS2026.Proposition5Replication.exists_cheapestModel
#print axioms BBS2026.Proposition5Replication.cheapestModel_cost_le
#print axioms BBS2026.Proposition5Replication.equation21_transformed
#print axioms BBS2026.Proposition5Replication.equation21
