import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.EfficientAllocationTheorem

/-!
# BBS2026 — REP-PROP06, step 1: Pointwise virtual-surplus allocation

Source: Bergemann, Bonatti and Smolin, *Menu Pricing of Large Language
Models*, arXiv:2502.07736v2 (2026), Section 5.2, equations (24)–(27),
Appendix A, p. 38.

The authors substitute virtual type φ(θ) for true type θ in
Proposition 5. A nonpositive virtual type receives zero quality;
a positive virtual type receives the efficient single-model
quality at that virtual type.

The monotonicity argument is supplied by comparing the two
optimality inequalities. It uses neither differentiability of
the lower-envelope cost function nor uniqueness of the chosen
model. A single selection is made as a function of virtual type,
so equal virtual types select the same allocation even at ties.

This is the allocation portion of Proposition 6 only. The
envelope transfer (27), IC/IR, integrability, and the expected
revenue/virtual-surplus identity (24) are separate obligations.
-/

open scoped BigOperators

namespace BBS2026
namespace Proposition6Replication
noncomputable section

open Proposition5Replication

/-- REP-PROP06-D01: Feasible global maximization of virtual surplus. -/
def IsVirtualOptimal {L : ℕ} (v σ : ℝ) (δ κ q : Fin L → ℝ) : Prop :=
  (∀ l, 0 ≤ q l) ∧
    ∀ y : Fin L → ℝ, (∀ l, 0 ≤ y l) →
      totalModelSurplus v σ δ κ y ≤ totalModelSurplus v σ δ κ q

/-- REP-PROP06-D02: Allocation specified by equations (25)–(26),
including the paper's exclusion region. -/
def IsPublishedAllocation {L : ℕ} (v : ℝ) (δ κ q : Fin L → ℝ) : Prop :=
  (v ≤ 0 ∧ q = fun _ => 0) ∨
    (0 < v ∧ ∃ j : Fin L,
      (∀ l, efficientSurplus v (δ l) (κ l) ≤ efficientSurplus v (δ j) (κ j)) ∧
      q = singleModel j (efficientQuality v (δ j) (κ j)))

/-- REP-PROP06-V01: Nonnegative qualities incur nonnegative cost. -/
theorem totalModelCost_nonneg {L : ℕ} (δ κ q : Fin L → ℝ)
    (hκ : ∀ l, 0 ≤ κ l) (hq : ∀ l, 0 ≤ q l) :
    0 ≤ totalModelCost δ κ q := by
  unfold totalModelCost qualityCost
  exact Finset.sum_nonneg (fun l _ =>
    mul_nonneg (hκ l) (Real.rpow_nonneg (hq l) _))

/-- REP-PROP06-V02: The zero quality vector generates zero quality
and zero cost. -/
theorem totalModelSurplus_zero {L : ℕ} (v σ : ℝ) (δ κ : Fin L → ℝ)
    (hσ : 0 < σ) (hδ : ∀ l, 0 < δ l) :
    totalModelSurplus v σ δ κ (fun _ => 0) = 0 := by
  have hq : aggregateModelQuality σ (fun _ : Fin L => 0) = 0 := by
    unfold aggregateModelQuality
    change (∑ l : Fin L, (0 : ℝ) ^ (1 / σ)) ^ σ = 0
    have hs : (∑ l : Fin L, (0 : ℝ) ^ (1 / σ)) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      exact Real.zero_rpow (ne_of_gt (one_div_pos.mpr hσ))
    rw [hs, Real.zero_rpow (ne_of_gt hσ)]
  have hc : totalModelCost δ κ (fun _ => 0) = 0 := by
    unfold totalModelCost
    apply Finset.sum_eq_zero
    intro l _
    unfold qualityCost
    rw [Real.zero_rpow (ne_of_gt (one_div_pos.mpr (hδ l))), mul_zero]
  unfold totalModelSurplus
  rw [hq, hc, mul_zero, sub_zero]

/-- REP-PROP06-V03: Exclusion is pointwise optimal when the
virtual type is nonpositive. -/
theorem zero_isVirtualOptimal {L : ℕ} (v σ : ℝ) (δ κ : Fin L → ℝ)
    (hv : v ≤ 0) (hσ : 0 < σ) (hδ : ∀ l, 0 < δ l)
    (hκ : ∀ l, 0 ≤ κ l) :
    IsVirtualOptimal v σ δ κ (fun _ => 0) := by
  refine ⟨fun _ => le_refl 0, ?_⟩
  intro y hy
  rw [totalModelSurplus_zero v σ δ κ hσ hδ]
  unfold totalModelSurplus
  exact sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg hv
      (aggregateModelQuality_nonneg σ y hy)).trans
      (totalModelCost_nonneg δ κ y hκ hy))

/-- REP-PROP06-V04: Proposition 5 supplies an optimal allocation
for every positive virtual type; the zero allocation handles all
other virtual types. -/
theorem exists_virtualAllocation {L : ℕ} (hL : 0 < L)
    (v σ : ℝ) (δ κ : Fin L → ℝ) (hσ : 0 < σ)
    (hδ : ∀ l, σ ≤ δ l) (hδ1 : ∀ l, δ l < 1)
    (hκ : ∀ l, 0 < κ l) :
    ∃ q : Fin L → ℝ, IsPublishedAllocation v δ κ q ∧
      IsVirtualOptimal v σ δ κ q := by
  by_cases hv : 0 < v
  · obtain ⟨j, hj, hn, _, hs, hg⟩ :=
      proposition5 hL v σ δ κ hv.le hσ hδ hδ1 hκ
    let q := singleModel j (efficientQuality v (δ j) (κ j))
    refine ⟨q, Or.inr ⟨hv, j, hj, rfl⟩, hn, ?_⟩
    intro y hy
    have hmem : totalModelSurplus v σ δ κ y ∈ attainableSurpluses v σ δ κ :=
      ⟨y, hy, rfl⟩
    exact (hg.2 hmem).trans_eq hs.symm
  · have hv' : v ≤ 0 := le_of_not_gt hv
    exact ⟨fun _ => 0, Or.inl ⟨hv', rfl⟩,
      zero_isVirtualOptimal v σ δ κ hv' hσ
        (fun l => hσ.trans_le (hδ l)) (fun l => (hκ l).le)⟩

/-- REP-PROP06-V05: The optimal aggregate quality is increasing
across strictly ordered virtual types, even with model switches.
This follows from the two revealed optimality inequalities. -/
theorem virtualOptimal_quality_mono {L : ℕ} (v₁ v₂ σ : ℝ)
    (δ κ q₁ q₂ : Fin L → ℝ) (hv : v₁ < v₂)
    (h₁ : IsVirtualOptimal v₁ σ δ κ q₁)
    (h₂ : IsVirtualOptimal v₂ σ δ κ q₂) :
    aggregateModelQuality σ q₁ ≤ aggregateModelQuality σ q₂ := by
  have ha := h₁.2 q₂ h₂.1
  have hb := h₂.2 q₁ h₁.1
  unfold totalModelSurplus at ha hb
  have hprod : 0 ≤ (v₂ - v₁) *
      (aggregateModelQuality σ q₂ - aggregateModelQuality σ q₁) := by
    nlinarith only [ha, hb]
  have hdiff : 0 ≤ aggregateModelQuality σ q₂ - aggregateModelQuality σ q₁ := by
    by_contra hn
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hv) (lt_of_not_ge hn)
    exact (not_lt_of_ge hprod) hneg
  exact sub_nonneg.mp hdiff

/-- REP-PROP06-V06: A single optimal virtual-type selection exists.
Composing it with a monotone virtual type gives a monotone quality
schedule. Equal virtual types have equal allocations by construction. -/
theorem exists_monotoneVirtualSchedule {L : ℕ} (hL : 0 < L)
    (φ : ℝ → ℝ) (hφ : Monotone φ) (σ : ℝ) (δ κ : Fin L → ℝ)
    (hσ : 0 < σ) (hδ : ∀ l, σ ≤ δ l) (hδ1 : ∀ l, δ l < 1)
    (hκ : ∀ l, 0 < κ l) :
    ∃ q : ℝ → Fin L → ℝ,
      (∀ θ, IsPublishedAllocation (φ θ) δ κ (q θ)) ∧
      (∀ θ, IsVirtualOptimal (φ θ) σ δ κ (q θ)) ∧
      Monotone (fun θ => aggregateModelQuality σ (q θ)) := by
  classical
  have hex : ∀ v : ℝ, ∃ q : Fin L → ℝ,
      IsPublishedAllocation v δ κ q ∧ IsVirtualOptimal v σ δ κ q :=
    fun v => exists_virtualAllocation hL v σ δ κ hσ hδ hδ1 hκ
  choose a ha using hex
  refine ⟨fun θ => a (φ θ), fun θ => (ha (φ θ)).1,
    fun θ => (ha (φ θ)).2, ?_⟩
  intro θ₁ θ₂ hθ
  change aggregateModelQuality σ (a (φ θ₁)) ≤
    aggregateModelQuality σ (a (φ θ₂))
  rcases eq_or_lt_of_le (hφ hθ) with heq | hlt
  · rw [heq]
  · exact virtualOptimal_quality_mono (φ θ₁) (φ θ₂) σ δ κ
      (a (φ θ₁)) (a (φ θ₂)) hlt (ha (φ θ₁)).2 (ha (φ θ₂)).2

end
end Proposition6Replication
end BBS2026

#print axioms BBS2026.Proposition6Replication.totalModelCost_nonneg
#print axioms BBS2026.Proposition6Replication.totalModelSurplus_zero
#print axioms BBS2026.Proposition6Replication.zero_isVirtualOptimal
#print axioms BBS2026.Proposition6Replication.exists_virtualAllocation
#print axioms BBS2026.Proposition6Replication.virtualOptimal_quality_mono
#print axioms BBS2026.Proposition6Replication.exists_monotoneVirtualSchedule
