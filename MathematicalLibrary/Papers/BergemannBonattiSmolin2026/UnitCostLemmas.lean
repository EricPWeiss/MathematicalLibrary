import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
# BBS2026 — REP-LEM03, step 1: Separate unit-cost indices

Source: Bergemann, Bonatti and Smolin, *Menu Pricing of Large Language
Models*, arXiv:2502.07736v2 (2026), Section 5.1, Assumption 1 and Lemma 3
(pp. 15–16); Appendix A, proof of Lemma 3, p. 37 (PDF page 38).

The authors define e = min {c · x | Ψ(x) ≥ 1} and the analogous fine-tuning
index, asserting finiteness, attainment and uniqueness. This module
formalizes that step for a generic single technology; instantiate it
separately for Ψ and Φ when their homogeneity degrees are positive.

The compactness and rescaling arguments below fill in the omitted proof
of the unit-cost assertion. They do NOT use the alternative proof of
Lemma 3 by jointly scaling inference and fine-tuning bundles.

Assumption audit:
* Strict concavity and positive-degree homogeneity come from the paper's
  positive-degree case; positive prices are the production-cost primitives.
* A positive-output witness makes the paper's positivity/nondegeneracy
  requirement explicit (also excludes an empty productive input space).
* Closedness of the unit superlevel set is an explicit technical hypothesis
  for attainment. Continuity on the closed orthant implies it; this is not
  silently inferred from interior differentiability or strict concavity.
* The zero-degree fine-tuning case is separate and is not proved here.

Names live under BBS2026.Lemma3Replication, so the existing alternative
cost modules can be kept unchanged. No dependence on those modules.
-/

open scoped BigOperators

namespace BBS2026
namespace Lemma3Replication
noncomputable section

/-- REP-LEM03-D01: Linear expenditure for a single technology. -/
def expenditure {n : ℕ} (c : Fin n → ℝ) (x : TokenVector n) : ℝ :=
  ∑ j : Fin n, c j * x.val j

/-- REP-LEM03-D02: Attainable expenditures at a target productivity. -/
def attainableCosts {n : ℕ} (F : TokenVector n → ℝ)
    (c : Fin n → ℝ) (q : ℝ) : Set ℝ :=
  {b | ∃ x : TokenVector n, q ≤ F x ∧ expenditure c x = b}

/-- REP-LEM03-D03: The unit-cost index, defined as an infimum until
attainment is proved. -/
def unitCost {n : ℕ} (F : TokenVector n → ℝ) (c : Fin n → ℝ) : ℝ :=
  sInf (attainableCosts F c 1)

/-- REP-LEM03-D04: A least-cost input vector for target q. -/
def IsInputCostMinimizer {n : ℕ} (F : TokenVector n → ℝ)
    (c : Fin n → ℝ) (q : ℝ) (x : TokenVector n) : Prop :=
  q ≤ F x ∧ ∀ y : TokenVector n, q ≤ F y → expenditure c x ≤ expenditure c y

/-- REP-LEM03-D05: Closedness of the unit superlevel set in ambient
coordinates, using the existing clamping extension. -/
def ClosedUnitSuperlevel {n : ℕ} (F : TokenVector n → ℝ) : Prop :=
  IsClosed {v : Fin n → ℝ | 1 ≤ F (clampTokens v)}

/-- REP-LEM03-U01: Continuity is sufficient for the explicit closedness
condition used in the attainment argument. -/
theorem closedUnitSuperlevel_of_continuous {n : ℕ} (F : TokenVector n → ℝ)
    (hF : Continuous (fun v : Fin n → ℝ => F (clampTokens v))) :
    ClosedUnitSuperlevel F := by
  unfold ClosedUnitSuperlevel
  exact isClosed_le continuous_const hF

/-- REP-LEM03-U02: Expenditure is nonnegative. -/
theorem expenditure_nonneg {n : ℕ} (c : Fin n → ℝ)
    (hc : ∀ j, 0 ≤ c j) (x : TokenVector n) : 0 ≤ expenditure c x := by
  unfold expenditure
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (x.property j))

/-- REP-LEM03-U03: Individual expenditure cannot exceed total expenditure. -/
theorem expenditure_coord_le {n : ℕ} (c : Fin n → ℝ)
    (hc : ∀ j, 0 ≤ c j) (x : TokenVector n) (j : Fin n) :
    c j * x.val j ≤ expenditure c x := by
  unfold expenditure
  exact Finset.single_le_sum (fun k _ => mul_nonneg (hc k) (x.property k))
    (Finset.mem_univ j)

/-- REP-LEM03-U04: Positive prices give a coordinatewise bound. -/
theorem coord_le_of_expenditure_le {n : ℕ} (c : Fin n → ℝ)
    (hc : ∀ j, 0 < c j) (x : TokenVector n) (B : ℝ)
    (hB : expenditure c x ≤ B) (j : Fin n) : x.val j ≤ B / c j := by
  apply (le_div_iff₀ (hc j)).2
  rw [mul_comm]
  exact (expenditure_coord_le c (fun k => (hc k).le) x j).trans hB

/-- REP-LEM03-U05: Expenditure scales linearly. -/
theorem expenditure_scale {n : ℕ} (c : Fin n → ℝ) (r : ℝ)
    (hr : 0 ≤ r) (x : TokenVector n) :
    expenditure c (scaleTokens r hr x) = r * expenditure c x := by
  unfold expenditure
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change c j * (r * x.val j) = r * (c j * x.val j)
  ring

/-- REP-LEM03-U06: Expenditure is linear under mixtures. -/
theorem expenditure_mix {n : ℕ} (c : Fin n → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : TokenVector n) :
    expenditure c (mixTokens a b ha hb x y) =
      a * expenditure c x + b * expenditure c y := by
  unfold expenditure
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change c j * (a * x.val j + b * y.val j) =
    a * (c j * x.val j) + b * (c j * y.val j)
  ring

/-- REP-LEM03-U07: A positive-output vector has strictly positive cost.
Uses positive-degree homogeneity at the origin (previously formalized). -/
theorem expenditure_pos_of_output_pos {n : ℕ} (F : TokenVector n → ℝ)
    (s : ℝ) (hs : 0 < s) (hhom : HomogeneousInference F s)
    (c : Fin n → ℝ) (hc : ∀ j, 0 < c j) (x : TokenVector n)
    (hx : 0 < F x) : 0 < expenditure c x := by
  by_contra hn
  have hB : expenditure c x ≤ 0 := le_of_not_gt hn
  have hz : x = zeroTokens n := by
    apply Subtype.ext
    funext j
    have hj := coord_le_of_expenditure_le c hc x 0 hB j
    rw [zero_div] at hj
    change x.val j = 0
    exact le_antisymm hj (x.property j)
  rw [hz, inference_zero_of_homogeneity F s hs hhom] at hx
  exact (lt_irrefl 0) hx

/-- REP-LEM03-U08: Clamp does not change an already nonnegative vector. -/
theorem clamp_eq {n : ℕ} (x : TokenVector n) : clampTokens x.val = x := by
  apply Subtype.ext
  funext j
  change max (x.val j) 0 = x.val j
  exact max_eq_left (x.property j)

/-- REP-LEM03-U09: Ambient linear expenditure is continuous. -/
theorem ambientExpenditure_continuous {n : ℕ} (c : Fin n → ℝ) :
    Continuous (fun v : Fin n → ℝ => ∑ j : Fin n, c j * v j) := by
  apply continuous_finset_sum
  intro j _
  exact continuous_const.mul (continuous_apply j)

/-- REP-LEM03-U10: A productive technology of positive degree can be
normalized to unit productivity. -/
theorem exists_unit_output {n : ℕ} (F : TokenVector n → ℝ) (s : ℝ)
    (hs : 0 < s) (hhom : HomogeneousInference F s)
    (x : TokenVector n) (hx : 0 < F x) :
    ∃ d : TokenVector n, F d = 1 := by
  let r : ℝ := (1 / F x) ^ (1 / s)
  have hb : 0 < 1 / F x := one_div_pos.mpr hx
  have hr : 0 < r := Real.rpow_pos_of_pos hb _
  have hp : r ^ s = 1 / F x := by
    change ((1 / F x) ^ (1 / s)) ^ s = _
    rw [← Real.rpow_mul hb.le,
      show (1 / s) * s = 1 by exact div_mul_cancel₀ 1 (ne_of_gt hs), Real.rpow_one]
  refine ⟨scaleTokens r hr.le x, ?_⟩
  calc
    F (scaleTokens r hr.le x) = r ^ s * F x := hhom r hr x
    _ = 1 := by rw [hp]; exact div_mul_cancel₀ 1 (ne_of_gt hx)

/-- REP-LEM03-U11: The unit-cost minimizer exists. This fills in the
compactness step omitted in Appendix A, using closedness explicitly. -/
theorem exists_unitCostMinimizer {n : ℕ} (F : TokenVector n → ℝ)
    (c : Fin n → ℝ) (hc : ∀ j, 0 < c j)
    (hclosed : ClosedUnitSuperlevel F) (x₀ : TokenVector n)
    (h₀ : 1 ≤ F x₀) : ∃ d : TokenVector n, IsInputCostMinimizer F c 1 d := by
  let B : ℝ := expenditure c x₀
  let S : Set (Fin n → ℝ) :=
    Set.Icc 0 (fun j => B / c j) ∩ {v | 1 ≤ F (clampTokens v)}
  have hS : IsCompact S := isCompact_Icc.inter_right hclosed
  have hmem (y : TokenVector n) (hy : 1 ≤ F y)
      (hyB : expenditure c y ≤ B) : y.val ∈ S := by
    refine ⟨⟨y.property, coord_le_of_expenditure_le c hc y B hyB⟩, ?_⟩
    change 1 ≤ F (clampTokens y.val)
    rw [clamp_eq]
    exact hy
  have hbase : x₀.val ∈ S := hmem x₀ h₀ (le_refl B)
  obtain ⟨v, hv, hmin⟩ := hS.exists_isMinOn ⟨x₀.val, hbase⟩
    (ambientExpenditure_continuous c).continuousOn
  have hvbounds : 0 ≤ v ∧ v ≤ (fun j => B / c j) := hv.1
  let d : TokenVector n := ⟨v, hvbounds.1⟩
  refine ⟨d, ?_, ?_⟩
  · have hprod : 1 ≤ F (clampTokens d.val) := hv.2
    rwa [clamp_eq] at hprod
  · intro y hy
    have hmin' := isMinOn_iff.mp hmin
    have hdB : expenditure c d ≤ B := hmin' _ hbase
    by_cases hyB : expenditure c y ≤ B
    · exact hmin' _ (hmem y hy hyB)
    · exact hdB.trans (le_of_lt (lt_of_not_ge hyB))

/-- REP-LEM03-U12: A minimizer produces exactly one unit. If output
exceeds one, proportional contraction strictly reduces expenditure. -/
theorem unitCostMinimizer_output_eq_one {n : ℕ} (F : TokenVector n → ℝ)
    (s : ℝ) (hs : 0 < s) (hhom : HomogeneousInference F s)
    (c : Fin n → ℝ) (hc : ∀ j, 0 < c j) (d : TokenVector n)
    (hd : IsInputCostMinimizer F c 1 d) : F d = 1 := by
  by_contra hne
  have hgt : 1 < F d := lt_of_le_of_ne hd.1 (Ne.symm hne)
  have hpos : 0 < F d := zero_lt_one.trans hgt
  let r : ℝ := (1 / F d) ^ (1 / s)
  have hb : 0 < 1 / F d := one_div_pos.mpr hpos
  have hb1 : 1 / F d < 1 := (div_lt_iff₀ hpos).2 (by simpa using hgt)
  have hr : 0 < r := Real.rpow_pos_of_pos hb _
  have hr1 : r < 1 := Real.rpow_lt_one hb.le hb1 (one_div_pos.mpr hs)
  have hp : r ^ s = 1 / F d := by
    change ((1 / F d) ^ (1 / s)) ^ s = _
    rw [← Real.rpow_mul hb.le,
      show (1 / s) * s = 1 by exact div_mul_cancel₀ 1 (ne_of_gt hs), Real.rpow_one]
  have hout : F (scaleTokens r hr.le d) = 1 := by
    calc
      F (scaleTokens r hr.le d) = r ^ s * F d := hhom r hr d
      _ = 1 := by rw [hp]; exact div_mul_cancel₀ 1 (ne_of_gt hpos)
  have hmin := hd.2 (scaleTokens r hr.le d) hout.ge
  rw [expenditure_scale] at hmin
  have hcpos := expenditure_pos_of_output_pos F s hs hhom c hc d hpos
  have hlt : r * expenditure c d < expenditure c d := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hr1 hcpos
  exact (not_lt_of_ge hmin) hlt

/-- REP-LEM03-U13: Strict concavity gives uniqueness: a midpoint of two
distinct minimizers would have the same cost and output strictly above 1,
contradicting saturation. -/
theorem unitCostMinimizer_unique {n : ℕ} (F : TokenVector n → ℝ)
    (s : ℝ) (hs : 0 < s) (hhom : HomogeneousInference F s)
    (hstrict : StrictlyConcaveTechnology F) (c : Fin n → ℝ)
    (hc : ∀ j, 0 < c j) (x y : TokenVector n)
    (hx : IsInputCostMinimizer F c 1 x)
    (hy : IsInputCostMinimizer F c 1 y) : x = y := by
  by_contra hne
  have hx1 := unitCostMinimizer_output_eq_one F s hs hhom c hc x hx
  have hy1 := unitCostMinimizer_output_eq_one F s hs hhom c hc y hy
  have hcost : expenditure c x = expenditure c y :=
    le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have hh : 0 < (1 / 2 : ℝ) := by norm_num
  let m := mixTokens (1 / 2) (1 / 2) hh.le hh.le x y
  have hgt : 1 < F m := by
    have h := hstrict x y hne (1 / 2) (1 / 2) hh hh (by norm_num)
    change (1 / 2 : ℝ) * F x + (1 / 2 : ℝ) * F y < F m at h
    rw [hx1, hy1] at h
    linarith
  have hmCost : expenditure c m = expenditure c x := by
    change expenditure c (mixTokens (1 / 2) (1 / 2) hh.le hh.le x y) = _
    rw [expenditure_mix, ← hcost]
    ring
  have hm : IsInputCostMinimizer F c 1 m := by
    refine ⟨hgt.le, ?_⟩
    intro z hz
    rw [hmCost]
    exact hx.2 z hz
  have hm1 := unitCostMinimizer_output_eq_one F s hs hhom c hc m hm
  linarith

/-- REP-LEM03-U14: The attained unit cost equals the defining infimum. -/
theorem unitCost_eq_expenditure {n : ℕ} (F : TokenVector n → ℝ)
    (c : Fin n → ℝ) (d : TokenVector n)
    (hd : IsInputCostMinimizer F c 1 d) : unitCost F c = expenditure c d := by
  have hleast : IsLeast (attainableCosts F c 1) (expenditure c d) := by
    constructor
    · exact ⟨d, hd.1, rfl⟩
    · intro b hb
      obtain ⟨y, hy, hb'⟩ := hb
      exact (hd.2 y hy).trans_eq hb'
  unfold unitCost
  exact hleast.csInf_eq

/-- REP-LEM03-U15: The complete unit-cost assertion in Appendix A, p. 37,
with the explicit closedness and productivity hypotheses above. -/
theorem unitCost_exists_unique_pos {n : ℕ} (F : TokenVector n → ℝ)
    (s : ℝ) (hs : 0 < s) (hhom : HomogeneousInference F s)
    (hstrict : StrictlyConcaveTechnology F) (c : Fin n → ℝ)
    (hc : ∀ j, 0 < c j) (hclosed : ClosedUnitSuperlevel F)
    (x : TokenVector n) (hx : 0 < F x) :
    (∃! d : TokenVector n, IsInputCostMinimizer F c 1 d) ∧
      0 < unitCost F c := by
  obtain ⟨d₀, hd₀⟩ := exists_unit_output F s hs hhom x hx
  obtain ⟨d, hd⟩ := exists_unitCostMinimizer F c hc hclosed d₀ hd₀.ge
  refine ⟨?_, ?_⟩
  · refine ⟨d, hd, ?_⟩
    intro y hy
    exact unitCostMinimizer_unique F s hs hhom hstrict c hc y d hy hd
  · rw [unitCost_eq_expenditure F c d hd]
    exact expenditure_pos_of_output_pos F s hs hhom c hc d (zero_lt_one.trans_le hd.1)

end
end Lemma3Replication
end BBS2026

#print axioms BBS2026.Lemma3Replication.closedUnitSuperlevel_of_continuous
#print axioms BBS2026.Lemma3Replication.expenditure_nonneg
#print axioms BBS2026.Lemma3Replication.expenditure_coord_le
#print axioms BBS2026.Lemma3Replication.coord_le_of_expenditure_le
#print axioms BBS2026.Lemma3Replication.expenditure_scale
#print axioms BBS2026.Lemma3Replication.expenditure_mix
#print axioms BBS2026.Lemma3Replication.expenditure_pos_of_output_pos
#print axioms BBS2026.Lemma3Replication.clamp_eq
#print axioms BBS2026.Lemma3Replication.ambientExpenditure_continuous
#print axioms BBS2026.Lemma3Replication.exists_unit_output
#print axioms BBS2026.Lemma3Replication.exists_unitCostMinimizer
#print axioms BBS2026.Lemma3Replication.unitCostMinimizer_output_eq_one
#print axioms BBS2026.Lemma3Replication.unitCostMinimizer_unique
#print axioms BBS2026.Lemma3Replication.unitCost_eq_expenditure
#print axioms BBS2026.Lemma3Replication.unitCost_exists_unique_pos
