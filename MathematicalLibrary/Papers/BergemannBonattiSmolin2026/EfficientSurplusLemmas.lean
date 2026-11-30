import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.SingleModelCostLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# BBS2026 — REP-PROP05, step 2: Efficient model-specific surplus

Source: arXiv:2502.07736v2, Section 5.1, equations (22)–(23),
Appendix A, p. 38, proof of Proposition 5.

The paper maximizes θ Q - κ Q^(1/δ) for δ = σ + σ̂ in (0,1).
We keep its first-order solution and use the supporting-line
inequality for the convex power cost to verify global optimality.
The resulting objective value is exactly the expression in (22).
We separately treat θ = 0, where the candidate is zero.
-/

open scoped BigOperators

namespace BBS2026
namespace Proposition5Replication
noncomputable section

/-- REP-PROP05-D06: Model-specific surplus. -/
def modelSurplus (θ δ κ q : ℝ) : ℝ := θ * q - qualityCost δ κ q

/-- REP-PROP05-D07: The quality in equation (23). -/
def efficientQuality (θ δ κ : ℝ) : ℝ :=
  (θ * δ / κ) ^ (δ / (1 - δ))

/-- REP-PROP05-D08: The maximum surplus in equation (22). -/
def efficientSurplus (θ δ κ : ℝ) : ℝ :=
  (1 - δ) * (δ / κ) ^ (δ / (1 - δ)) * θ ^ (1 / (1 - δ))

/-- REP-PROP05-S01: Positive type implies a positive candidate. -/
theorem efficientQuality_pos (θ δ κ : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hκ : 0 < κ) :
    0 < efficientQuality θ δ κ :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hθ hδ) hκ) _

/-- REP-PROP05-S02: The candidate satisfies the first-order power equation. -/
theorem efficientQuality_power (θ δ κ : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (hd1 : δ < 1) (hκ : 0 < κ) :
    efficientQuality θ δ κ ^ (1 / δ - 1) = θ * δ / κ := by
  unfold efficientQuality
  rw [← Real.rpow_mul (div_nonneg (mul_nonneg hθ hδ.le) hκ.le),
    show (δ / (1 - δ)) * (1 / δ - 1) = 1 by
      field_simp [ne_of_gt hδ, ne_of_gt (sub_pos.mpr hd1)] <;> ring,
    Real.rpow_one]

/-- REP-PROP05-S03: Derivative of the surplus at any nonnegative quality. -/
theorem modelSurplus_hasDerivAt (θ δ κ q : ℝ)
    (hδ : 0 < δ) (hd1 : δ < 1) :
    HasDerivAt (fun x : ℝ => modelSurplus θ δ κ x)
      (θ - κ * ((1 / δ) * q ^ (1 / δ - 1))) q := by
  have hp : 1 ≤ 1 / δ := (le_div_iff₀ hδ).2 (by simpa using hd1.le)
  have hc := (Real.hasDerivAt_rpow_const (x := q) (p := 1 / δ)
    (Or.inr hp)).const_mul κ
  have hv := (hasDerivAt_id q).const_mul θ
  simpa only [modelSurplus, qualityCost, Pi.sub_apply, mul_one, id_eq] using hv.sub hc

/-- REP-PROP05-S04: Stationarity at the authors' quality. -/
theorem efficientQuality_stationary (θ δ κ : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (hd1 : δ < 1) (hκ : 0 < κ) :
    HasDerivAt (fun q : ℝ => modelSurplus θ δ κ q) 0
      (efficientQuality θ δ κ) := by
  have h := modelSurplus_hasDerivAt θ δ κ (efficientQuality θ δ κ) hδ hd1
  rw [efficientQuality_power θ δ κ hθ hδ hd1 hκ] at h
  have heq : θ - κ * ((1 / δ) * (θ * δ / κ)) = 0 := by
    field_simp [ne_of_gt hδ, ne_of_gt hκ] <;> ring
  rwa [heq] at h

/-- REP-PROP05-S05: At a positive candidate, cost is δ times gross value. -/
theorem efficientQuality_cost (θ δ κ : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hd1 : δ < 1) (hκ : 0 < κ) :
    qualityCost δ κ (efficientQuality θ δ κ) =
      θ * δ * efficientQuality θ δ κ := by
  let a := efficientQuality θ δ κ
  have ha : 0 < a := efficientQuality_pos θ δ κ hθ hδ hκ
  have hp : a ^ (1 / δ - 1) = θ * δ / κ :=
    efficientQuality_power θ δ κ hθ.le hδ hd1 hκ
  change κ * a ^ (1 / δ) = θ * δ * a
  rw [show (1 / δ : ℝ) = (1 / δ - 1) + 1 by ring,
    Real.rpow_add ha, Real.rpow_one, hp]
  field_simp [ne_of_gt hκ] <;> ring

/-- REP-PROP05-S06: Convexity of the power cost gives the tangent
lower bound at the first-order candidate. -/
theorem efficientQuality_cost_support (θ δ κ q : ℝ)
    (hθ : 0 < θ) (hδ : 0 < δ) (hd1 : δ < 1) (hκ : 0 < κ)
    (hq : 0 ≤ q) :
    qualityCost δ κ (efficientQuality θ δ κ) +
      θ * (q - efficientQuality θ δ κ) ≤ qualityCost δ κ q := by
  let a := efficientQuality θ δ κ
  have ha : 0 < a := efficientQuality_pos θ δ κ hθ hδ hκ
  have hp : 1 ≤ 1 / δ := (le_div_iff₀ hδ).2 (by simpa using hd1.le)
  have hr : 0 ≤ q / a := div_nonneg hq ha.le
  have hshift : -1 ≤ q / a - 1 := by linarith
  have h := one_add_mul_self_le_rpow_one_add hshift hp
  rw [show 1 + (q / a - 1) = q / a by ring] at h
  have hb := mul_le_mul_of_nonneg_right h
    (mul_nonneg hκ.le (Real.rpow_nonneg ha.le (1 / δ)))
  rw [Real.div_rpow hq ha.le] at hb
  have hbalance : κ * a ^ (1 / δ) = θ * δ * a :=
    efficientQuality_cost θ δ κ hθ hδ hd1 hκ
  have hright : (q ^ (1 / δ) / a ^ (1 / δ)) * (κ * a ^ (1 / δ)) =
      κ * q ^ (1 / δ) := by
    field_simp [ne_of_gt (Real.rpow_pos_of_pos ha (1 / δ))] <;> ring
  rw [hright, hbalance] at hb
  have hleft : (1 + (1 / δ) * (q / a - 1)) * (θ * δ * a) =
      θ * δ * a + θ * (q - a) := by
    field_simp [ne_of_gt hδ, ne_of_gt ha] <;> ring
  rw [hleft] at hb
  change κ * a ^ (1 / δ) + θ * (q - a) ≤ κ * q ^ (1 / δ)
  rwa [hbalance]

/-- REP-PROP05-S07: The quality in (23) is a global maximizer. -/
theorem efficientQuality_maximizes (θ δ κ q : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (hd1 : δ < 1) (hκ : 0 < κ)
    (hq : 0 ≤ q) :
    modelSurplus θ δ κ q ≤ modelSurplus θ δ κ (efficientQuality θ δ κ) := by
  rcases eq_or_lt_of_le hθ with hz | hp
  · subst θ
    have hzero : efficientQuality 0 δ κ = 0 := by
      unfold efficientQuality
      rw [zero_mul, zero_div,
        Real.zero_rpow (ne_of_gt (div_pos hδ (sub_pos.mpr hd1)))]
    rw [hzero]
    unfold modelSurplus qualityCost
    rw [Real.zero_rpow (ne_of_gt (one_div_pos.mpr hδ))]
    simp only [zero_mul, mul_zero, sub_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hκ.le (Real.rpow_nonneg hq (1 / δ)))
  · have h := efficientQuality_cost_support θ δ κ q hp hδ hd1 hκ hq
    unfold modelSurplus
    linarith

/-- REP-PROP05-S08: Evaluate the surplus at the optimum, exactly as (22). -/
theorem efficientQuality_surplus (θ δ κ : ℝ)
    (hθ : 0 ≤ θ) (hδ : 0 < δ) (hd1 : δ < 1) (hκ : 0 < κ) :
    modelSurplus θ δ κ (efficientQuality θ δ κ) = efficientSurplus θ δ κ := by
  rcases eq_or_lt_of_le hθ with hz | hp
  · subst θ
    have hzero : efficientQuality 0 δ κ = 0 := by
      unfold efficientQuality
      rw [zero_mul, zero_div,
        Real.zero_rpow (ne_of_gt (div_pos hδ (sub_pos.mpr hd1)))]
    rw [hzero]
    unfold modelSurplus qualityCost efficientSurplus
    rw [Real.zero_rpow (ne_of_gt (one_div_pos.mpr hδ)),
      Real.zero_rpow (ne_of_gt (one_div_pos.mpr (sub_pos.mpr hd1)))]
    ring
  · unfold modelSurplus
    rw [efficientQuality_cost θ δ κ hp hδ hd1 hκ]
    unfold efficientQuality efficientSurplus
    rw [show θ * δ / κ = θ * (δ / κ) by ring,
      Real.mul_rpow hθ (div_nonneg hδ.le hκ.le)]
    have he : 1 + δ / (1 - δ) = 1 / (1 - δ) := by
      field_simp [ne_of_gt (sub_pos.mpr hd1)] <;> ring
    rw [← he, Real.rpow_add hp, Real.rpow_one]
    ring

/-- REP-PROP05-S09: A model with the largest value in (22) exists. -/
theorem exists_efficientModel {L : ℕ} (hL : 0 < L)
    (θ : ℝ) (δ κ : Fin L → ℝ) :
    ∃ j : Fin L, ∀ l, efficientSurplus θ (δ l) (κ l) ≤
      efficientSurplus θ (δ j) (κ j) := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun l : Fin L => efficientSurplus θ (δ l) (κ l))
    (show (Finset.univ : Finset (Fin L)).Nonempty from
      ⟨⟨0, hL⟩, Finset.mem_univ _⟩)
  exact ⟨j, fun l => hj l (Finset.mem_univ _)⟩

end
end Proposition5Replication
end BBS2026

#print axioms BBS2026.Proposition5Replication.efficientQuality_pos
#print axioms BBS2026.Proposition5Replication.efficientQuality_power
#print axioms BBS2026.Proposition5Replication.modelSurplus_hasDerivAt
#print axioms BBS2026.Proposition5Replication.efficientQuality_stationary
#print axioms BBS2026.Proposition5Replication.efficientQuality_cost
#print axioms BBS2026.Proposition5Replication.efficientQuality_cost_support
#print axioms BBS2026.Proposition5Replication.efficientQuality_maximizes
#print axioms BBS2026.Proposition5Replication.efficientQuality_surplus
#print axioms BBS2026.Proposition5Replication.exists_efficientModel
