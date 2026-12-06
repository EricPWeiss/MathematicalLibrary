import MathematicalLibrary.Research.CrossingCostScreening.SortingTheorem

/-!
GEN/BRIDGE: pairwise crossing cutoffs and zero-profit boundary cases.
All equilibrium claims are on the full-measure good set. A positive
cost crossing need not be reached in equilibrium. No existence or
participation claim is made. The same results apply to any pair of
firms in a finite oligopoly, not just duopoly.
-/

open Set MeasureTheory Filter
open ChadeSwinkels2021 BBSChadeSwinkels

namespace CrossingCostScreening
noncomputable section

theorem bbs_cost_efficiency {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (θ : ℝ) (hg : GoodType (bbsPrimitives κ β H h) s θ)
    (i j : Fin N) (hi : i ∈ winningFirms (bbsPrimitives κ β H h) s θ) :
    powerCost (κ i) (β i) ((s i).val.action θ) ≤
      powerCost (κ j) (β j) ((s i).val.action θ) := by
  have he := efficientFirm_at_goodType _ s θ hg i hi j
  change -powerCost (κ j) (β j) ((s i).val.action θ) ≤
    -powerCost (κ i) (β i) ((s i).val.action θ) at he
  linarith only [he]

/-- At every good type, an accepted contract's profit is bounded
by the cost advantage relative to ANY distinct rival. -/
theorem bbs_profit_bound {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (θ : ℝ) (hg : GoodType (bbsPrimitives κ β H h) s θ)
    (i j : Fin N) (hne : j ≠ i)
    (hi : i ∈ winningFirms (bbsPrimitives κ β H h) s θ) :
    0 ≤ (s i).val.transfer θ - powerCost (κ i) (β i) ((s i).val.action θ) ∧
    (s i).val.transfer θ - powerCost (κ i) (β i) ((s i).val.action θ) ≤
      powerCost (κ j) (β j) ((s i).val.action θ) -
        powerCost (κ i) (β i) ((s i).val.action θ) := by
  have hp := transaction_profit_bound _ s θ hg i j hne hi
  unfold transactionProfit at hp
  rw [BBSChadeSwinkels.firmPayoff_eq] at hp
  change _ ∧ _ ≤ -powerCost (κ i) (β i) ((s i).val.action θ) -
    -powerCost (κ j) (β j) ((s i).val.action θ) at hp
  exact ⟨hp.1,by linarith only [hp.2]⟩

/-- If the high-exponent firm wins, its positive quality lies weakly
below the pairwise total-cost crossing. -/
theorem lowFirm_quality_le_crossing {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (θ : ℝ) (hg : GoodType (bbsPrimitives κ β H h) s θ)
    (i j : Fin N) (hi : i ∈ winningFirms (bbsPrimitives κ β H h) s θ)
    (hκi : 0 < κ i) (hκj : 0 < κ j) (hb : β j < β i)
    (hq : 0 < (s i).val.action θ) :
    (s i).val.action θ ≤ crossing (κ i) (κ j) (β i) (β j) := by
  by_contra hn
  have hlt := (powerCost_gt_iff _ _ _ _ _ hκi hκj hb hq).2 (lt_of_not_ge hn)
  exact (not_lt_of_ge (bbs_cost_efficiency κ β H h s θ hg i j hi)) hlt

/-- If the low-exponent firm wins, its positive quality lies weakly
above the pairwise total-cost crossing. -/
theorem highFirm_quality_ge_crossing {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (θ : ℝ) (hg : GoodType (bbsPrimitives κ β H h) s θ)
    (i j : Fin N) (hj : j ∈ winningFirms (bbsPrimitives κ β H h) s θ)
    (hκi : 0 < κ i) (hκj : 0 < κ j) (hb : β j < β i)
    (hq : 0 < (s j).val.action θ) :
    crossing (κ i) (κ j) (β i) (β j) ≤ (s j).val.action θ := by
  by_contra hn
  have hlt := (powerCost_lt_iff _ _ _ _ _ hκi hκj hb hq).2 (lt_of_not_ge hn)
  exact (not_lt_of_ge (bbs_cost_efficiency κ β H h s θ hg j i hj)) hlt

theorem equal_cost_zero_profit {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (θ : ℝ) (hg : GoodType (bbsPrimitives κ β H h) s θ)
    (i j : Fin N) (hne : j ≠ i)
    (hi : i ∈ winningFirms (bbsPrimitives κ β H h) s θ)
    (he : powerCost (κ i) (β i) ((s i).val.action θ) =
      powerCost (κ j) (β j) ((s i).val.action θ)) :
    transactionProfit (bbsPrimitives κ β H h) i (s i) θ = 0 := by
  have hp := bbs_profit_bound κ β H h s θ hg i j hne hi
  unfold transactionProfit
  rw [BBSChadeSwinkels.firmPayoff_eq]
  linarith only [hp.1,hp.2,he]

theorem zero_quality_zero_transfer {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (θ : ℝ) (hg : GoodType (bbsPrimitives κ β H h) s θ)
    (i j : Fin N) (hne : j ≠ i)
    (hi : i ∈ winningFirms (bbsPrimitives κ β H h) s θ)
    (hβi : 1 < β i) (hβj : 1 < β j)
    (hq : (s i).val.action θ = 0) :
    (s i).val.transfer θ = 0 := by
  have hz₁ : powerCost (κ i) (β i) 0 = 0 := by
    simp [powerCost,Real.zero_rpow (ne_of_gt (by linarith : 0 < β i))]
  have hz₂ : powerCost (κ j) (β j) 0 = 0 := by
    simp [powerCost,Real.zero_rpow (ne_of_gt (by linarith : 0 < β j))]
  have hp := bbs_profit_bound κ β H h s θ hg i j hne hi
  rw [hq,hz₁,hz₂] at hp
  linarith only [hp.1,hp.2]

/-- Reverse sorting at two positive-quality types is possible only
at the exact common cost crossing, with zero profit for both
accepted contracts. This includes non-adjacent firms. -/
theorem reversed_assignments_at_crossing {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (i j : Fin N) (hij : i < j)
    (hκi : 0 < κ i) (hκj : 0 < κ j) (hb : β j < β i)
    (x y : ℝ) (hxy : x < y)
    (hx : GoodType (bbsPrimitives κ β H h) s x)
    (hy : GoodType (bbsPrimitives κ β H h) s y)
    (hj : j ∈ winningFirms (bbsPrimitives κ β H h) s x)
    (hi : i ∈ winningFirms (bbsPrimitives κ β H h) s y)
    (hq : 0 < (s j).val.action x) :
    let Q := crossing (κ i) (κ j) (β i) (β j)
    (s j).val.action x = Q ∧ (s i).val.action y = Q ∧
      transactionProfit (bbsPrimitives κ β H h) j (s j) x = 0 ∧
      transactionProfit (bbsPrimitives κ β H h) i (s i) y = 0 := by
  let Q := crossing (κ i) (κ j) (β i) (β j)
  have hm := pooled_action_mono _ s j i x y hx.1 hy.1 hxy hj hi
  have hxQ : Q ≤ (s j).val.action x :=
    highFirm_quality_ge_crossing κ β H h s x hx i j hj hκi hκj hb hq
  have hyQ : (s i).val.action y ≤ Q :=
    lowFirm_quality_le_crossing κ β H h s y hy i j hi hκi hκj hb (hq.trans_le hm)
  have ex : (s j).val.action x = Q := le_antisymm (hm.trans hyQ) hxQ
  have ey : (s i).val.action y = Q := le_antisymm hyQ (hxQ.trans hm)
  have he : powerCost (κ i) (β i) Q = powerCost (κ j) (β j) Q :=
    powerCost_eq_at_crossing _ _ _ _ hκi hκj hb
  refine ⟨ex,ey,?_,?_⟩
  · apply equal_cost_zero_profit κ β H h s x hx j i (ne_of_lt hij) hj
    rw [ex]
    exact he.symm
  · apply equal_cost_zero_profit κ β H h s y hy i j (ne_of_gt hij) hi
    rw [ey]
    exact he

/-- Among transactions yielding strictly positive profit to the
higher-indexed firm, reverse sorting is impossible, even allowing
zero quality for other types. -/
theorem positiveProfit_no_reverse {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (i j : Fin N) (hij : i < j)
    (hκi : 0 < κ i) (hκj : 0 < κ j)
    (hβi : 1 < β i) (hβj : 1 < β j) (hb : β j < β i)
    (x y : ℝ) (hxy : x < y)
    (hx : GoodType (bbsPrimitives κ β H h) s x)
    (hy : GoodType (bbsPrimitives κ β H h) s y)
    (hj : j ∈ winningFirms (bbsPrimitives κ β H h) s x)
    (hi : i ∈ winningFirms (bbsPrimitives κ β H h) s y)
    (hp : 0 < transactionProfit (bbsPrimitives κ β H h) j (s j) x) :
    False := by
  by_cases hq : 0 < (s j).val.action x
  · have he := reversed_assignments_at_crossing κ β H h s i j hij
      hκi hκj hb x y hxy hx hy hj hi hq
    have hz : transactionProfit (bbsPrimitives κ β H h) j (s j) x = 0 := he.2.2.1
    linarith only [hp,hz]
  · have hz : (s j).val.action x = 0 :=
      le_antisymm (le_of_not_gt hq) ((s j).property.1 x hx.1)
    have ht := zero_quality_zero_transfer κ β H h s x hx j i (ne_of_lt hij)
      hj hβj hβi hz
    unfold transactionProfit at hp
    rw [BBSChadeSwinkels.firmPayoff_eq,hz,ht] at hp
    simp [powerCost,Real.zero_rpow (ne_of_gt (by linarith : 0 < β j))] at hp

/-- Economic corollary: on a common full-measure set, profitable
transactions cannot reverse the ordering of firm exponents. -/
theorem bbs_nash_positiveProfit_sorting {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (hne : IsNash (bbsPrimitives κ β H h) s)
    (hκ : ∀ i, 0 < κ i) (hb : ∀ i, 1 < β i)
    (horder : ∀ i j, i < j → β j < β i)
    (hc : ContinuousOn h typeSet) (hh : ∀ θ ∈ typeSet, 0 < h θ) :
    ∃ G : Set ℝ, (∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1), θ ∈ G) ∧
      ∀ x y, x ∈ G → y ∈ G → x < y → ∀ i j : Fin N, i < j →
        j ∈ winningFirms (bbsPrimitives κ β H h) s x →
        i ∈ winningFirms (bbsPrimitives κ β H h) s y →
        transactionProfit (bbsPrimitives κ β H h) j (s j) x = 0 := by
  refine ⟨{θ | GoodType (bbsPrimitives κ β H h) s θ},
    ae_goodType_of_nash _ s hne (bbs_continuous_combinedValue κ β H h hb) hc hh, ?_⟩
  intro x y hx hy hxy i j hij hj hi
  have hn := hx.2.1 j hj
  apply le_antisymm _ hn
  by_contra hp
  exact positiveProfit_no_reverse κ β H h s i j hij (hκ i) (hκ j)
    (hb i) (hb j) (horder i j hij) x y hxy hx hy hj hi (lt_of_not_ge hp)

end
end CrossingCostScreening

#print axioms CrossingCostScreening.bbs_cost_efficiency
#print axioms CrossingCostScreening.bbs_profit_bound
#print axioms CrossingCostScreening.lowFirm_quality_le_crossing
#print axioms CrossingCostScreening.highFirm_quality_ge_crossing
#print axioms CrossingCostScreening.equal_cost_zero_profit
#print axioms CrossingCostScreening.zero_quality_zero_transfer
#print axioms CrossingCostScreening.reversed_assignments_at_crossing

#print axioms CrossingCostScreening.positiveProfit_no_reverse
#print axioms CrossingCostScreening.bbs_nash_positiveProfit_sorting
