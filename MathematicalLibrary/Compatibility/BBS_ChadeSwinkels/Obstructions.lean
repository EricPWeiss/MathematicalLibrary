import MathematicalLibrary.Compatibility.BBS_ChadeSwinkels.Correspondence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# BRIDGE — technological obstructions
BBS Lemma 3: C(Q) = κ Q^β, β = 1/δ > 1, κ > 0.
CS Section 3: strict increasing differences in firm index/action
and strictly positive lower endpoint slope of combined value.

The two crossings below are mathematical consequences of power costs,
not published CS results and not equilibrium claims. No weaker
ordering assumption or extension game is introduced.
-/

open Set

namespace BBSChadeSwinkels
noncomputable section
open ChadeSwinkels2021

def crossing (k₁ k₂ p₁ p₂ : ℝ) : ℝ :=
  (k₂ / k₁) ^ (1 / (p₁ - p₂))

def marginalCost (κ β q : ℝ) : ℝ :=
  κ * β * q ^ (β - 1)

def marginalCrossing (κ₁ κ₂ β₁ β₂ : ℝ) : ℝ :=
  crossing (κ₁ * β₁) (κ₂ * β₂) (β₁ - 1) (β₂ - 1)

theorem crossing_pos (k₁ k₂ p₁ p₂ : ℝ)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) :
    0 < crossing k₁ k₂ p₁ p₂ :=
  Real.rpow_pos_of_pos (div_pos h₂ h₁) _

theorem crossing_power (k₁ k₂ p₁ p₂ : ℝ)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hp : p₂ < p₁) :
    crossing k₁ k₂ p₁ p₂ ^ (p₁ - p₂) = k₂ / k₁ := by
  unfold crossing
  rw [← Real.rpow_mul (div_nonneg h₂.le h₁.le),
    div_mul_cancel₀ 1 (ne_of_gt (sub_pos.mpr hp)), Real.rpow_one]

/-- At positive quality, the higher exponent technology is cheaper
exactly below its unique positive total-cost crossing. -/
theorem powerCost_lt_iff (k₁ k₂ p₁ p₂ q : ℝ)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hp : p₂ < p₁) (hq : 0 < q) :
    powerCost k₁ p₁ q < powerCost k₂ p₂ q ↔
      q < crossing k₁ k₂ p₁ p₂ := by
  have he : q ^ p₁ = q ^ (p₁ - p₂) * q ^ p₂ := by
    rw [← Real.rpow_add hq, sub_add_cancel]
  unfold powerCost
  rw [he, ← mul_assoc]
  have hpos : 0 < q ^ p₂ := Real.rpow_pos_of_pos hq p₂
  have cancelRight (a b : ℝ) : a * q ^ p₂ < b * q ^ p₂ ↔ a < b := by
    constructor
    · intro hab
      by_contra hn
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (le_of_not_gt hn) hpos.le)) hab
    · intro hab
      exact mul_lt_mul_of_pos_right hab hpos
  rw [cancelRight]
  rw [mul_comm k₁, ← lt_div_iff₀ h₁, ← crossing_power k₁ k₂ p₁ p₂ h₁ h₂ hp]
  exact Real.rpow_lt_rpow_iff hq.le
    (crossing_pos k₁ k₂ p₁ p₂ h₁ h₂).le (sub_pos.mpr hp)

theorem powerCost_gt_iff (k₁ k₂ p₁ p₂ q : ℝ)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hp : p₂ < p₁) (hq : 0 < q) :
    powerCost k₂ p₂ q < powerCost k₁ p₁ q ↔
      crossing k₁ k₂ p₁ p₂ < q := by
  have he : q ^ p₁ = q ^ (p₁ - p₂) * q ^ p₂ := by
    rw [← Real.rpow_add hq, sub_add_cancel]
  unfold powerCost
  rw [he, ← mul_assoc]
  have hpos : 0 < q ^ p₂ := Real.rpow_pos_of_pos hq p₂
  have cancelRight (a b : ℝ) : a * q ^ p₂ < b * q ^ p₂ ↔ a < b := by
    constructor
    · intro hab
      by_contra hn
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (le_of_not_gt hn) hpos.le)) hab
    · intro hab
      exact mul_lt_mul_of_pos_right hab hpos
  rw [cancelRight]
  rw [mul_comm k₁, ← div_lt_iff₀ h₁, ← crossing_power k₁ k₂ p₁ p₂ h₁ h₂ hp]
  exact Real.rpow_lt_rpow_iff
    (crossing_pos k₁ k₂ p₁ p₂ h₁ h₂).le hq.le (sub_pos.mpr hp)

theorem powerCost_eq_at_crossing (k₁ k₂ p₁ p₂ : ℝ)
    (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hp : p₂ < p₁) :
    powerCost k₁ p₁ (crossing k₁ k₂ p₁ p₂) =
      powerCost k₂ p₂ (crossing k₁ k₂ p₁ p₂) := by
  let q := crossing k₁ k₂ p₁ p₂
  have hq : 0 < q := crossing_pos k₁ k₂ p₁ p₂ h₁ h₂
  apply le_antisymm
  · exact le_of_not_gt (fun h => (lt_irrefl q)
      ((powerCost_gt_iff k₁ k₂ p₁ p₂ q h₁ h₂ hp hq).1 h))
  · exact le_of_not_gt (fun h => (lt_irrefl q)
      ((powerCost_lt_iff k₁ k₂ p₁ p₂ q h₁ h₂ hp hq).1 h))

theorem powerCost_hasDerivAt (κ β q : ℝ) (hq : 0 < q) :
    HasDerivAt (powerCost κ β) (marginalCost κ β q) q := by
  have h := (Real.hasDerivAt_rpow_const
    (x := q) (p := β) (Or.inl (ne_of_gt hq))).const_mul κ
  unfold powerCost marginalCost
  convert h using 1 <;> ring

theorem powerCost_hasDerivAt_zero (κ β : ℝ) (hβ : 1 < β) :
    HasDerivAt (powerCost κ β) 0 0 := by
  have h := (Real.hasDerivAt_rpow_const
    (x := 0) (p := β) (Or.inr hβ.le)).const_mul κ
  unfold powerCost
  convert h using 1 <;> simp [Real.zero_rpow (ne_of_gt (sub_pos.mpr hβ))]

theorem marginalCost_lt_iff (κ₁ κ₂ β₁ β₂ q : ℝ)
    (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) (hβ₂ : 1 < β₂)
    (hβ : β₂ < β₁) (hq : 0 < q) :
    marginalCost κ₁ β₁ q < marginalCost κ₂ β₂ q ↔
      q < marginalCrossing κ₁ κ₂ β₁ β₂ :=
  powerCost_lt_iff (κ₁ * β₁) (κ₂ * β₂) (β₁ - 1) (β₂ - 1) q
    (mul_pos h₁ (by linarith)) (mul_pos h₂ (by linarith)) (by linarith) hq

theorem marginalCost_gt_iff (κ₁ κ₂ β₁ β₂ q : ℝ)
    (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) (hβ₂ : 1 < β₂)
    (hβ : β₂ < β₁) (hq : 0 < q) :
    marginalCost κ₂ β₂ q < marginalCost κ₁ β₁ q ↔
      marginalCrossing κ₁ κ₂ β₁ β₂ < q :=
  powerCost_gt_iff (κ₁ * β₁) (κ₂ * β₂) (β₁ - 1) (β₂ - 1) q
    (mul_pos h₁ (by linarith)) (mul_pos h₂ (by linarith)) (by linarith) hq

theorem crossing_order (κ₁ κ₂ β₁ β₂ : ℝ)
    (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) (hβ₂ : 1 < β₂) (hβ : β₂ < β₁) :
    0 < marginalCrossing κ₁ κ₂ β₁ β₂ ∧
      marginalCrossing κ₁ κ₂ β₁ β₂ < crossing κ₁ κ₂ β₁ β₂ := by
  have hb₁ : 0 < β₁ := by linarith
  have hb₂ : 0 < β₂ := by linarith
  constructor
  · exact crossing_pos _ _ _ _ (mul_pos h₁ hb₁) (mul_pos h₂ hb₂)
  · unfold marginalCrossing crossing
    rw [show β₁ - 1 - (β₂ - 1) = β₁ - β₂ by ring]
    apply Real.rpow_lt_rpow
    · exact div_nonneg (mul_pos h₂ hb₂).le (mul_pos h₁ hb₁).le
    · apply (div_lt_iff₀ (mul_pos h₁ hb₁)).2
      have hh : κ₂ / κ₁ * κ₁ = κ₂ := div_mul_cancel₀ _ (ne_of_gt h₁)
      calc
        κ₂ * β₂ < κ₂ * β₁ := mul_lt_mul_of_pos_left hβ h₂
        _ = κ₂ / κ₁ * (κ₁ * β₁) := by rw [← mul_assoc, hh]
    · exact one_div_pos.mpr (sub_pos.mpr hβ)

/-- Between the two crossings, the lower total-cost firm has higher
marginal cost. This is a comparative-advantage observation, not sorting. -/
theorem cost_marginal_disagreement (κ₁ κ₂ β₁ β₂ q : ℝ)
    (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) (hβ₂ : 1 < β₂) (hβ : β₂ < β₁)
    (hq : 0 < q) (hm : marginalCrossing κ₁ κ₂ β₁ β₂ < q)
    (hc : q < crossing κ₁ κ₂ β₁ β₂) :
    powerCost κ₁ β₁ q < powerCost κ₂ β₂ q ∧
      marginalCost κ₂ β₂ q < marginalCost κ₁ β₁ q :=
  ⟨(powerCost_lt_iff _ _ _ _ _ h₁ h₂ hβ hq).2 hc,
    (marginalCost_gt_iff _ _ _ _ _ h₁ h₂ hβ₂ hβ hq).2 hm⟩

/-- CS lower interiority fails under the natural zero-intercept BBS
mapping, independently of any proposed equilibrium. -/
theorem lowerInteriority_fails {N : ℕ} (κ β : Fin N → ℝ) (H h : ℝ → ℝ)
    (n : Fin N) (hβ : 1 < β n) (hh : 0 < h 0) :
    ¬ LowerInteriority (bbsPrimitives κ β H h) := by
  intro hi
  have hd : HasDerivWithinAt (combinedValue (bbsPrimitives κ β H h) n)
      0 actionSet 0 := by
    have hfun : combinedValue (bbsPrimitives κ β H h) n =
        -powerCost (κ n) (β n) := by
      funext a
      exact combinedValue_eq κ β H h n a
    rw [hfun]
    have hd' := (powerCost_hasDerivAt_zero (κ n) (β n) hβ).neg
    simpa only [neg_zero] using
      (hd'.hasDerivWithinAt (s := actionSet))
  have hu : UniqueDiffWithinAt ℝ actionSet 0 := by
    unfold actionSet
    exact uniqueDiffWithinAt_Ici (0 : ℝ)
  have he := hd.derivWithin hu
  have ht := hi n
  change 1 / h 0 < derivWithin (combinedValue (bbsPrimitives κ β H h) n)
    actionSet 0 at ht
  rw [he] at ht
  exact (not_lt_of_ge (one_div_pos.mpr hh).le) ht

/-- Strict increasing differences from the common zero-cost origin
would force a global total-cost ordering. A genuine positive cost
crossing therefore obstructs the original CS ordering. -/
theorem strictFirmOrdering_fails_of_crossing {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (i j : Fin N) (hij : i < j)
    (hi : 1 < β i) (hj : 1 < β j) (q : ℝ) (hq : 0 < q)
    (hc : powerCost (κ i) (β i) q < powerCost (κ j) (β j) q) :
    ¬ StrictFirmOrdering (bbsPrimitives κ β H h) := by
  intro ho
  have hzero : (0 : ℝ) ∈ actionSet := by simp [actionSet]
  have hqmem : q ∈ actionSet := by simpa [actionSet] using hq.le
  have hh := ho i j hij 0 q hzero hqmem hq
  change -powerCost (κ i) (β i) q - -powerCost (κ i) (β i) 0 <
    -powerCost (κ j) (β j) q - -powerCost (κ j) (β j) 0 at hh
  have hz₁ : powerCost (κ i) (β i) 0 = 0 := by
    simp [powerCost, Real.zero_rpow (ne_of_gt (by linarith : 0 < β i))]
  have hz₂ : powerCost (κ j) (β j) 0 = 0 := by
    simp [powerCost, Real.zero_rpow (ne_of_gt (by linarith : 0 < β j))]
  rw [hz₁, hz₂] at hh
  linarith only [hh, hc]

/-- For distinct BBS exponents and positive coefficients, whichever
firm is indexed lower is cheaper somewhere. Thus no strict global
ordering of these two firms can satisfy the CS assumption. -/
theorem heterogeneousOrdering_fails {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (i j : Fin N) (hij : i < j)
    (hi : 1 < β i) (hj : 1 < β j) (hκi : 0 < κ i) (hκj : 0 < κ j)
    (hne : β i ≠ β j) :
    ¬ StrictFirmOrdering (bbsPrimitives κ β H h) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let Q := crossing (κ j) (κ i) (β j) (β i)
    have hQ : 0 < Q := crossing_pos _ _ _ _ hκj hκi
    have hq : 0 < Q + 1 := by linarith
    exact strictFirmOrdering_fails_of_crossing κ β H h i j hij hi hj (Q + 1) hq
      ((powerCost_gt_iff _ _ _ _ _ hκj hκi hlt hq).2 (by change Q < Q + 1; linarith))
  · let Q := crossing (κ i) (κ j) (β i) (β j)
    have hQ : 0 < Q := crossing_pos _ _ _ _ hκi hκj
    have hq : 0 < Q / 2 := by linarith
    exact strictFirmOrdering_fails_of_crossing κ β H h i j hij hi hj (Q / 2) hq
      ((powerCost_lt_iff _ _ _ _ _ hκi hκj hgt hq).2 (by change Q / 2 < Q; linarith))

end
end BBSChadeSwinkels

#print axioms BBSChadeSwinkels.crossing_pos
#print axioms BBSChadeSwinkels.crossing_power
#print axioms BBSChadeSwinkels.powerCost_lt_iff
#print axioms BBSChadeSwinkels.powerCost_gt_iff
#print axioms BBSChadeSwinkels.powerCost_eq_at_crossing
#print axioms BBSChadeSwinkels.powerCost_hasDerivAt
#print axioms BBSChadeSwinkels.powerCost_hasDerivAt_zero
#print axioms BBSChadeSwinkels.marginalCost_lt_iff
#print axioms BBSChadeSwinkels.marginalCost_gt_iff
#print axioms BBSChadeSwinkels.crossing_order
#print axioms BBSChadeSwinkels.cost_marginal_disagreement
#print axioms BBSChadeSwinkels.lowerInteriority_fails
#print axioms BBSChadeSwinkels.strictFirmOrdering_fails_of_crossing
#print axioms BBSChadeSwinkels.heterogeneousOrdering_fails
