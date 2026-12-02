import MathematicalLibrary.Papers.ChadeSwinkels2021.ProfitableMenus

/-!
REP: Section 3 and supplement S1.1. Profit integrability for every
IC profile, with continuity of primitive values and density.
Use the subtype [0,1] to avoid imposing regularity outside the type
space. This is a draft pending compilation.
-/

open Set MeasureTheory
open scoped BigOperators

namespace ChadeSwinkels2021
noncomputable section

theorem winning_iff {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (θ : ℝ) :
    n ∈ winningFirms E s θ ↔
      ∀ j, surplus E (s j).val θ ≤ surplus E (s n).val θ := by
  classical
  simp [winningFirms]

theorem winningProbability_nonneg {N : ℕ} (E : Environment N)
    (s : Profile E) (n : Fin N) (θ : ℝ) :
    0 ≤ winningProbability E s n θ := by
  classical
  unfold winningProbability
  split_ifs
  · positivity
  · exact le_rfl

theorem winningProbability_le_one {N : ℕ} (E : Environment N)
    (s : Profile E) (n : Fin N) (θ : ℝ) :
    winningProbability E s n θ ≤ 1 := by
  classical
  unfold winningProbability
  split_ifs with h
  · have hc : 0 < (winningFirms E s θ).card :=
      Finset.card_pos.mpr ⟨n,h⟩
    have hc' : (1 : ℝ) ≤ ((winningFirms E s θ).card : ℝ) := by
      exact_mod_cast hc
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hc')).2 (by simpa using hc')
  · norm_num

theorem winningProbability_pos_iff {N : ℕ} (E : Environment N)
    (s : Profile E) (n : Fin N) (θ : ℝ) :
    0 < winningProbability E s n θ ↔ n ∈ winningFirms E s θ := by
  classical
  unfold winningProbability
  split_ifs with h
  · have hc : 0 < (winningFirms E s θ).card := Finset.card_pos.mpr ⟨n,h⟩
    have hp : (0 : ℝ) < ((winningFirms E s θ).card : ℝ) := by exact_mod_cast hc
    simp [h, one_div_pos.mpr hp]
  · simp [h]

theorem winning_set_measurable {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) :
    MeasurableSet {θ : typeSet | n ∈ winningFirms E s θ.val} := by
  have he : {θ : typeSet | n ∈ winningFirms E s θ.val} =
      ⋂ j : Fin N, {θ : typeSet | surplus E (s j).val θ.val ≤
        surplus E (s n).val θ.val} := by
    ext θ
    simp [winning_iff]
  rw [he]
  exact MeasurableSet.iInter (fun j =>
    measurableSet_le (surplus_measurableOnTypes E (s j))
      (surplus_measurableOnTypes E (s n)))

theorem winningProbability_measurable {N : ℕ} (E : Environment N)
    (s : Profile E) (n : Fin N) :
    Measurable (fun θ : typeSet => winningProbability E s n θ.val) := by
  classical
  have hc : (fun θ : typeSet => ((winningFirms E s θ.val).card : ℝ)) =
      (fun θ : typeSet => ∑ j : Fin N,
        if j ∈ winningFirms E s θ.val then (1 : ℝ) else 0) := by
    funext θ
    rw [← Finset.sum_filter]
    simp
  have hm : Measurable (fun θ : typeSet => ((winningFirms E s θ.val).card : ℝ)) := by
    rw [hc]
    apply Finset.measurable_fun_sum
    intro j _
    exact Measurable.ite (winning_set_measurable E s j) measurable_const measurable_const
  unfold winningProbability
  exact Measurable.ite (winning_set_measurable E s n)
    (measurable_const.div hm) measurable_const

theorem netTransfer_measurableOnTypes {N : ℕ} (E : Environment N) (m : Strategy E) :
    Measurable (fun θ : typeSet => netTransfer E m.val θ.val) := by
  have he : (fun θ : typeSet => netTransfer E m.val θ.val) =
      fun θ : typeSet => θ.val * m.val.action θ.val - surplus E m.val θ.val := by
    funext θ
    have h := surplus_eq_scalar E m.val θ.val
    linarith only [h]
  rw [he]
  exact (measurable_subtype_coe.mul (action_measurableOnTypes E m)).sub
    (surplus_measurableOnTypes E m)

theorem transactionProfit_measurable {N : ℕ} (E : Environment N)
    (n : Fin N) (m : Strategy E)
    (hV : ContinuousOn (combinedValue E n) actionSet) :
    Measurable (fun θ : typeSet => transactionProfit E n m θ.val) := by
  let a : typeSet → actionSet := fun θ => ⟨m.val.action θ.val, m.property.1 θ.val θ.property⟩
  have ha : Measurable a := (action_measurableOnTypes E m).subtype_mk
  have hv : Measurable (fun θ : typeSet => combinedValue E n (m.val.action θ.val)) :=
    hV.domRestrict.measurable.comp ha
  have he : (fun θ : typeSet => transactionProfit E n m θ.val) =
      fun θ : typeSet => combinedValue E n (m.val.action θ.val) +
        netTransfer E m.val θ.val := by
    funext θ
    exact (contractOf_profit E n m θ.val).symm
  rw [he]
  exact hv.add (netTransfer_measurableOnTypes E m)

theorem transactionProfit_bounded {N : ℕ} (E : Environment N) (n : Fin N)
    (m : Strategy E) (hV : ContinuousOn (combinedValue E n) actionSet) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ typeSet, |transactionProfit E n m θ| ≤ B := by
  let A := m.val.action 1
  have hA : 0 ≤ A := m.property.1 1 one_mem_typeSet
  have hcont : ContinuousOn (fun a => |combinedValue E n a|) (Icc 0 A) :=
    hV.abs.mono (fun a ha => ha.1)
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 A).Nonempty from ⟨0,le_rfl,hA⟩) hcont
  let B := |combinedValue E n a| + |surplus E m.val 1| +
    |A - surplus E m.val 0|
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro θ hθ
  have h1 := hmax (show m.val.action θ ∈ Icc 0 A from action_bounds E m θ hθ)
  have h2 := netTransfer_bounds E m θ hθ
  have hb : |netTransfer E m.val θ| ≤
      |surplus E m.val 1| + |A - surplus E m.val 0| := by
    apply abs_le.mpr
    constructor
    · have h := le_abs_self (surplus E m.val 1)
      have h' := abs_nonneg (A - surplus E m.val 0)
      linarith only [h2.1,h,h']
    · have h := le_abs_self (A - surplus E m.val 0)
      have h' := abs_nonneg (surplus E m.val 1)
      linarith only [h2.2,h,h']
  rw [← contractOf_profit E n m θ]
  change |combinedValue E n (m.val.action θ) + netTransfer E m.val θ| ≤ B
  exact (abs_add_le _ _).trans (by dsimp [B]; linarith only [h1,hb])

/-- Every expected-profit integral is well-defined, not merely a
totalized Bochner integral evaluated on an arbitrary function. -/
theorem profitIntegrable_of_continuous {N : ℕ} (E : Environment N)
    (s : Profile E) (n : Fin N)
    (hV : ContinuousOn (combinedValue E n) actionSet)
    (hh : ContinuousOn E.h typeSet) :
    ProfitIntegrable E s n := by
  have hm : Measurable (fun θ : typeSet => profitIntegrand E s n θ.val) := by
    change Measurable (fun θ : typeSet =>
      transactionProfit E n (s n) θ.val * winningProbability E s n θ.val * E.h θ.val)
    exact ((transactionProfit_measurable E n (s n) hV).mul
      (winningProbability_measurable E s n)).mul hh.domRestrict.measurable
  have hs : MeasurableSet typeSet := measurableSet_Icc
  have ham := aemeasurable_restrict_of_measurable_subtype
    (μ := (volume : Measure ℝ)) hs hm
  obtain ⟨B, hB, hBound⟩ := transactionProfit_bounded E n (s n) hV
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show typeSet.Nonempty from ⟨0,zero_mem_typeSet⟩) hh.abs
  let K := B * |E.h x|
  have hK : 0 ≤ K := mul_nonneg hB (abs_nonneg _)
  have hpoint (θ : ℝ) (hθ : θ ∈ typeSet) :
      ‖profitIntegrand E s n θ‖ ≤ K := by
    have hp := winningProbability_nonneg E s n θ
    have hp1 := winningProbability_le_one E s n θ
    have hb := hBound θ hθ
    have hd := hmax hθ
    change |transactionProfit E n (s n) θ * winningProbability E s n θ * E.h θ| ≤ K
    rw [abs_mul, abs_mul, abs_of_nonneg hp]
    have hmul : |transactionProfit E n (s n) θ| * winningProbability E s n θ ≤ B := by
      calc
        _ ≤ |transactionProfit E n (s n) θ| * 1 :=
          mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
        _ ≤ B := by simpa using hb
    exact mul_le_mul hmul hd (abs_nonneg _) hB
  have hi : IntegrableOn (profitIntegrand E s n) typeSet volume := by
    have hc : Integrable (fun _ : ℝ => K) (volume.restrict typeSet) := by
      haveI : IsFiniteMeasure (volume.restrict typeSet) := by
        unfold typeSet
        infer_instance
      exact integrable_const K
    exact hc.mono ham.aestronglyMeasurable
      (ae_restrict_of_forall_mem hs (fun θ hθ => by
        simpa [Real.norm_eq_abs, abs_of_nonneg hK] using hpoint θ hθ))
  unfold ProfitIntegrable
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).2 hi

end
end ChadeSwinkels2021

#print axioms ChadeSwinkels2021.winning_iff
#print axioms ChadeSwinkels2021.winningProbability_nonneg
#print axioms ChadeSwinkels2021.winningProbability_le_one
#print axioms ChadeSwinkels2021.winningProbability_pos_iff
#print axioms ChadeSwinkels2021.winning_set_measurable
#print axioms ChadeSwinkels2021.winningProbability_measurable
#print axioms ChadeSwinkels2021.netTransfer_measurableOnTypes
#print axioms ChadeSwinkels2021.transactionProfit_measurable
#print axioms ChadeSwinkels2021.transactionProfit_bounded
#print axioms ChadeSwinkels2021.profitIntegrable_of_continuous
