import MathematicalLibrary.Papers.ChadeSwinkels2021.NoPoaching
import MathematicalLibrary.Papers.ChadeSwinkels2021.SortingCore
import MathematicalLibrary.Compatibility.BBS_ChadeSwinkels.Obstructions
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
GEN/BRIDGE — competitive screening under crossing total costs.
Separate from the published-paper replication. We retain exclusive
purchasing, private values and the original equal tie-breaking game.
We weaken strict increasing differences to strict single crossing of
relative firm values on strictly positive actions. We do NOT assert
existence, relevance of every firm, the full original PS theorem,
or equivalence to the BBS multi-provider purchasing game.

The equilibrium implication uses the AE PP and NP proofs, and
makes no claim about arbitrary null-set contracts. Draft pending
local compilation and source audit.
-/

open Set MeasureTheory Filter
open ChadeSwinkels2021 BBSChadeSwinkels

namespace CrossingCostScreening
noncomputable section

/-- Only the sign of the relative technological advantage must cross
strictly once. Zero action is deliberately excluded. -/
def PositiveSingleCrossing {N : ℕ} (E : Environment N) : Prop :=
  ∀ i j : Fin N, i < j → ∀ a b : ℝ, 0 < a → a < b →
    E.V i a ≤ E.V j a → E.V i b < E.V j b

theorem singleCrossing_of_strictOrdering {N : ℕ} (E : Environment N)
    (h : StrictFirmOrdering E) : PositiveSingleCrossing E := by
  intro i j hij a b ha hab hval
  have hb : 0 < b := ha.trans hab
  have ho := h i j hij a b ha.le hb.le hab
  linarith only [ho,hval]

/-- At a good type, all winning contracts have nonnegative incumbent
profit and nonpositive imitation profit for every other firm. -/
def GoodType {N : ℕ} (E : Environment N) (s : Profile E) (θ : ℝ) : Prop :=
  θ ∈ typeSet ∧
  (∀ i ∈ winningFirms E s θ, 0 ≤ transactionProfit E i (s i) θ) ∧
  (∀ i j : Fin N, i ≠ j → j ∈ winningFirms E s θ →
    contractProfit E i (contractOf E (s j) θ) ≤ 0)

theorem ae_goodType_of_nash {N : ℕ} (E : Environment N) (s : Profile E)
    (hne : IsNash E s)
    (hV : ∀ i, ContinuousOn (combinedValue E i) actionSet)
    (hc : ContinuousOn E.h typeSet) (hh : ∀ θ ∈ typeSet, 0 < E.h θ) :
    ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1), GoodType E s θ := by
  have hpp := nash_positiveProfits E s hne hV hc hh
  have hp : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1),
      ∀ i ∈ winningFirms E s θ, 0 ≤ transactionProfit E i (s i) θ :=
    (ae_all_iff).2 hpp
  have hn := nash_noPoachingAE E s hne hV hc hh
  filter_upwards [hp, hn, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
    with θ h1 h2 h3
  exact ⟨⟨h3.1.le,h3.2⟩,h1,h2⟩

theorem efficientFirm_at_goodType {N : ℕ} (E : Environment N) (s : Profile E)
    (θ : ℝ) (hg : GoodType E s θ) (i : Fin N) (hi : i ∈ winningFirms E s θ) :
    EfficientFirmAt E i ((s i).val.action θ) := by
  intro j
  change E.V j ((s i).val.action θ) ≤ E.V i ((s i).val.action θ)
  by_cases hj : j = i
  · subst j
    exact le_rfl
  · have hp := hg.2.1 i hi
    have hn := hg.2.2 j i hj hi
    rw [← contractOf_profit E i (s i) θ] at hp
    unfold contractProfit contractOf combinedValue at hp hn
    linarith only [hp,hn]

/-- Positive-quality reverse sorting can occur only at equal action.
No global marginal-cost ordering is required. -/
theorem reversed_assignment_equal_action {N : ℕ} (E : Environment N)
    (s : Profile E) (hsc : PositiveSingleCrossing E)
    (i j : Fin N) (hij : i < j)
    (x y : ℝ) (hxy : x < y) (hx : GoodType E s x) (hy : GoodType E s y)
    (hj : j ∈ winningFirms E s x) (hi : i ∈ winningFirms E s y)
    (ha : 0 < (s j).val.action x) :
    (s j).val.action x = (s i).val.action y := by
  have hm := pooled_action_mono E s j i x y hx.1 hy.1 hxy hj hi
  apply le_antisymm hm
  by_contra hn
  have hlt : (s j).val.action x < (s i).val.action y := lt_of_not_ge hn
  have h1 := efficientFirm_at_goodType E s x hx j hj i
  have h2 := efficientFirm_at_goodType E s y hy i hi j
  exact (not_lt_of_ge h2) (hsc i j hij _ _ ha hlt h1)

/-- The general equilibrium sorting theorem is expressed using a
single full-measure set of types, so it applies to ANY pair from it,
not merely almost every pair independently. -/
theorem nash_sorting_up_to_equal_actions {N : ℕ} (E : Environment N)
    (s : Profile E) (hne : IsNash E s)
    (hV : ∀ i, ContinuousOn (combinedValue E i) actionSet)
    (hc : ContinuousOn E.h typeSet) (hh : ∀ θ ∈ typeSet, 0 < E.h θ)
    (hsc : PositiveSingleCrossing E) :
    ∃ G : Set ℝ, (∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1), θ ∈ G) ∧
      ∀ x y, x ∈ G → y ∈ G → x < y → ∀ i j : Fin N, i < j →
        j ∈ winningFirms E s x → i ∈ winningFirms E s y →
        0 < (s j).val.action x →
        (s j).val.action x = (s i).val.action y := by
  refine ⟨{θ | GoodType E s θ}, ae_goodType_of_nash E s hne hV hc hh, ?_⟩
  intro x y hx hy hxy i j hij hj hi ha
  exact reversed_assignment_equal_action E s hsc i j hij x y hxy hx hy hj hi ha

/-- General bound on the profit extracted from any accepted contract
at a good type. The right side is relative technological advantage. -/
theorem transaction_profit_bound {N : ℕ} (E : Environment N) (s : Profile E)
    (θ : ℝ) (hg : GoodType E s θ) (i j : Fin N)
    (hne : j ≠ i) (hi : i ∈ winningFirms E s θ) :
    0 ≤ transactionProfit E i (s i) θ ∧
    transactionProfit E i (s i) θ ≤
      E.V i ((s i).val.action θ) - E.V j ((s i).val.action θ) := by
  refine ⟨hg.2.1 i hi, ?_⟩
  have hn := hg.2.2 j i hne hi
  rw [← contractOf_profit E i (s i) θ]
  unfold contractProfit contractOf combinedValue at *
  linarith only [hn]

/-- BBS quality costs satisfy the weaker ordering if firm indices
are ordered by strictly decreasing exponents. -/
theorem bbs_positiveSingleCrossing {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (hκ : ∀ i, 0 < κ i)
    (hβ : ∀ i j, i < j → β j < β i) :
    PositiveSingleCrossing (bbsPrimitives κ β H h) := by
  intro i j hij a b ha hab hv
  change -powerCost (κ i) (β i) a ≤ -powerCost (κ j) (β j) a at hv
  change -powerCost (κ i) (β i) b < -powerCost (κ j) (β j) b
  let c := crossing (κ i) (κ j) (β i) (β j)
  have hc : c ≤ a := by
    by_contra hn
    have hl := (powerCost_lt_iff _ _ _ _ _ (hκ i) (hκ j) (hβ i j hij) ha).2
      (lt_of_not_ge hn)
    linarith only [hv,hl]
  have hb := (powerCost_gt_iff _ _ _ _ _ (hκ i) (hκ j) (hβ i j hij)
    (ha.trans hab)).2 (hc.trans_lt hab)
  linarith only [hb]

theorem bbs_continuous_combinedValue {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (hβ : ∀ i, 1 < β i) (i : Fin N) :
    ContinuousOn (combinedValue (bbsPrimitives κ β H h) i) actionSet := by
  have hc : Continuous (powerCost (κ i) (β i)) := by
    unfold powerCost
    exact continuous_const.mul (Real.continuous_rpow_const (by linarith [hβ i]))
  have he : combinedValue (bbsPrimitives κ β H h) i = fun a => -powerCost (κ i) (β i) a := by
    funext a
    exact combinedValue_eq κ β H h i a
  rw [he]
  exact hc.neg.continuousOn

/-- Main crossing-cost application: every Nash profile in the
specified exclusive BBS scalar game has the stated sorting property.
No assumption of equilibrium existence is concealed in the result. -/
theorem bbs_nash_sorting {N : ℕ} (κ β : Fin N → ℝ) (H h : ℝ → ℝ)
    (s : Profile (bbsPrimitives κ β H h))
    (hne : IsNash (bbsPrimitives κ β H h) s)
    (hκ : ∀ i, 0 < κ i) (hb : ∀ i, 1 < β i)
    (horder : ∀ i j, i < j → β j < β i)
    (hc : ContinuousOn h typeSet) (hh : ∀ θ ∈ typeSet, 0 < h θ) :
    ∃ G : Set ℝ, (∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1), θ ∈ G) ∧
      ∀ x y, x ∈ G → y ∈ G → x < y → ∀ i j : Fin N, i < j →
        j ∈ winningFirms (bbsPrimitives κ β H h) s x →
        i ∈ winningFirms (bbsPrimitives κ β H h) s y →
        0 < (s j).val.action x →
        (s j).val.action x = (s i).val.action y :=
  nash_sorting_up_to_equal_actions _ s hne
    (bbs_continuous_combinedValue κ β H h hb) hc hh
    (bbs_positiveSingleCrossing κ β H h hκ horder)

end
end CrossingCostScreening

#print axioms CrossingCostScreening.singleCrossing_of_strictOrdering
#print axioms CrossingCostScreening.ae_goodType_of_nash
#print axioms CrossingCostScreening.efficientFirm_at_goodType
#print axioms CrossingCostScreening.reversed_assignment_equal_action
#print axioms CrossingCostScreening.nash_sorting_up_to_equal_actions
#print axioms CrossingCostScreening.transaction_profit_bound
#print axioms CrossingCostScreening.bbs_positiveSingleCrossing
#print axioms CrossingCostScreening.bbs_continuous_combinedValue
#print axioms CrossingCostScreening.bbs_nash_sorting
