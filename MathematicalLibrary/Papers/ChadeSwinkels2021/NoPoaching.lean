import MathematicalLibrary.Papers.ChadeSwinkels2021.PositiveProfits

/-!
CS Appendix A.2, Proposition 3: mimic the pooled menu, remove
loss-making offers, then raise utility by epsilon. Here we prove
the almost-everywhere version needed by the crossing-cost bridge.
We select, for each potential poacher, its most profitable contract
among all utility-maximizing incumbent offers. This tie selection
is a technical variant of the source's common one-sided pooled
action selection, and avoids a separate differentiation-at-ties
argument. The source's pointwise Proposition 3 still needs its
one-sided continuity upgrade. No ordering or lower interiority
hypothesis is used.
-/

open Set MeasureTheory Filter

namespace ChadeSwinkels2021
noncomputable section

def NoPoachingAE {N : ℕ} (E : Environment N) (s : Profile E) : Prop :=
  ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1),
    ∀ i j : Fin N, i ≠ j → j ∈ winningFirms E s θ →
      contractProfit E i (contractOf E (s j) θ) ≤ 0

theorem winningFirms_nonempty {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (θ : ℝ) : (winningFirms E s θ).Nonempty := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun j => surplus E (s j).val θ) ⟨n,Finset.mem_univ _⟩
  exact ⟨j,(winning_iff E s j θ).2 (fun k => hj k (Finset.mem_univ _))⟩

theorem exists_bestWinningContract {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (θ : ℝ) :
    ∃ j ∈ winningFirms E s θ, ∀ k ∈ winningFirms E s θ,
      contractProfit E n (contractOf E (s k) θ) ≤
        contractProfit E n (contractOf E (s j) θ) :=
  Finset.exists_max_image _ _ (winningFirms_nonempty E s n θ)

/-- A pooled direct menu choosing the most profitable winning
contract for the candidate poacher. Pooled IC follows from each
firm's IC and the fact that the chosen offer maximizes utility. -/
theorem exists_pooled_strategy {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) :
    ∃ m : Strategy E, ∀ θ ∈ typeSet,
      (∀ j, surplus E (s j).val θ ≤ surplus E m.val θ) ∧
      (∃ j ∈ winningFirms E s θ, surplus E m.val θ = surplus E (s j).val θ) ∧
      (∀ j ∈ winningFirms E s θ,
        contractProfit E n (contractOf E (s j) θ) ≤ transactionProfit E n m θ) := by
  classical
  let k : ℝ → Fin N := fun θ => Classical.choose (exists_bestWinningContract E s n θ)
  have hk (θ : ℝ) := Classical.choose_spec (exists_bestWinningContract E s n θ)
  let m : Menu := ⟨fun θ => (s (k θ)).val.action θ,
    fun θ => (s (k θ)).val.transfer θ⟩
  have hw (θ : ℝ) : k θ ∈ winningFirms E s θ := (hk θ).1
  have hm : IsIC E m := by
    intro θ hθ r hr
    change agentPayoff E ((s (k r)).val.action r) θ ((s (k r)).val.transfer r) ≤
      agentPayoff E ((s (k θ)).val.action θ) θ ((s (k θ)).val.transfer θ)
    exact ((s (k r)).property.2 θ hθ r hr).trans
      ((winning_iff E s (k θ) θ).1 (hw θ) (k r))
  let p : Strategy E := ⟨m,⟨fun θ hθ => (s (k θ)).property.1 θ hθ,hm⟩⟩
  refine ⟨p, ?_⟩
  intro θ hθ
  refine ⟨(winning_iff E s (k θ) θ).1 (hw θ), ⟨k θ,hw θ,rfl⟩, ?_⟩
  intro j hj
  rw [← contractOf_profit E n p θ]
  change contractProfit E n (contractOf E (s j) θ) ≤
    contractProfit E n (contractOf E (s (k θ)) θ)
  exact (hk θ).2 j hj

def raiseSurplus {N : ℕ} (E : Environment N) (m : Strategy E) (ε : ℝ) : Strategy E :=
  ⟨⟨m.val.action, fun θ => m.val.transfer θ - ε⟩, by
    constructor
    · exact m.property.1
    · intro θ hθ r hr
      have h := m.property.2 θ hθ r hr
      change agentValue E (m.val.action r) θ - (m.val.transfer r - ε) ≤
        agentValue E (m.val.action θ) θ - (m.val.transfer θ - ε)
      unfold agentPayoff at h
      linarith only [h]⟩

theorem raiseSurplus_utility {N : ℕ} (E : Environment N) (m : Strategy E)
    (ε θ : ℝ) :
    surplus E (raiseSurplus E m ε).val θ = surplus E m.val θ + ε := by
  unfold surplus raiseSurplus agentPayoff
  ring

theorem raiseSurplus_profit {N : ℕ} (E : Environment N) (n : Fin N)
    (m : Strategy E) (ε θ : ℝ) :
    transactionProfit E n (raiseSurplus E m ε) θ = transactionProfit E n m θ - ε := by
  unfold transactionProfit firmPayoff raiseSurplus
  ring

theorem wins_alone_of_strict {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (θ : ℝ)
    (h : ∀ j : Fin N, j ≠ n → surplus E (s j).val θ < surplus E (s n).val θ) :
    winningProbability E s n θ = 1 := by
  classical
  have he : winningFirms E s θ = {n} := by
    ext j
    rw [winning_iff, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hn
      exact (not_lt_of_ge (hj n)) (h j hn)
    · intro hj
      subst j
      intro k
      by_cases hk : k = n
      · subst k
        exact le_rfl
      · exact (h k hk).le
  simp [winningProbability, he]

theorem winProbability_lt_one_of_rival {N : ℕ} (E : Environment N)
    (s : Profile E) (i j : Fin N) (θ : ℝ) (hne : i ≠ j)
    (hj : j ∈ winningFirms E s θ) : winningProbability E s i θ < 1 := by
  classical
  unfold winningProbability
  split_ifs with hi
  · have hc : 1 < (winningFirms E s θ).card :=
      Finset.one_lt_card_iff.mpr ⟨i,j,hi,hj,hne⟩
    have hc' : (1 : ℝ) < ((winningFirms E s θ).card : ℝ) := by exact_mod_cast hc
    exact (div_lt_iff₀ (lt_trans zero_lt_one hc')).2 (by simpa using hc')
  · norm_num

def pooledBound {N : ℕ} (E : Environment N) (n : Fin N) (m : Strategy E)
    (θ : ℝ) : ℝ := max 0 (transactionProfit E n m θ) * E.h θ

theorem pooledBound_integrable {N : ℕ} (E : Environment N) (n : Fin N)
    (m : Strategy E) (hV : ContinuousOn (combinedValue E n) actionSet)
    (hh : ContinuousOn E.h typeSet) :
    IntervalIntegrable (pooledBound E n m) volume 0 1 := by
  have hm : Measurable (fun θ : typeSet => pooledBound E n m θ.val) :=
    (measurable_const.max (transactionProfit_measurable E n m hV)).mul hh.domRestrict.measurable
  have hs : MeasurableSet typeSet := measurableSet_Icc
  have ham := aemeasurable_restrict_of_measurable_subtype
    (μ := (volume : Measure ℝ)) hs hm
  obtain ⟨B,hB,hb⟩ := transactionProfit_bounded E n m hV
  obtain ⟨x,hx,hxmax⟩ := isCompact_Icc.exists_isMaxOn
    (show typeSet.Nonempty from ⟨0,zero_mem_typeSet⟩) hh.abs
  let K := B * |E.h x|
  have hK : 0 ≤ K := mul_nonneg hB (abs_nonneg _)
  have hi : IntegrableOn (pooledBound E n m) typeSet volume := by
    haveI : IsFiniteMeasure (volume.restrict typeSet) := by unfold typeSet; infer_instance
    apply (integrable_const K).mono ham.aestronglyMeasurable
    apply ae_restrict_of_forall_mem hs
    intro θ hθ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hK]
    unfold pooledBound
    rw [abs_mul, abs_of_nonneg (le_max_left 0 _)]
    exact mul_le_mul (max_le hB ((le_abs_self _).trans (hb θ hθ)))
      (hxmax hθ) (abs_nonneg _) hB
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).2 hi

/-- Raising the utility of a pruned pooled menu wins all its retained
types. Elsewhere any loss is at most epsilon per transaction. -/
theorem pooled_deviation_bound {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (m p : Strategy E)
    (hm : ∀ θ ∈ typeSet, ∀ j, surplus E (s j).val θ ≤ surplus E m.val θ)
    (hp : ∀ θ ∈ typeSet, 0 ≤ transactionProfit E n p θ)
    (he : ∀ θ ∈ safeTypes E n m,
      p.val.action θ = m.val.action θ ∧ p.val.transfer θ = m.val.transfer θ)
    (hh : ∀ θ ∈ typeSet, 0 < E.h θ) (ε : ℝ) (hε : 0 < ε)
    (θ : ℝ) (hθ : θ ∈ typeSet) :
    pooledBound E n m θ - ε * E.h θ ≤
      profitIntegrand E (deviate s n (raiseSurplus E p ε)) n θ := by
  let d := deviate s n (raiseSurplus E p ε)
  have hd : d n = raiseSurplus E p ε := deviate_self s n _
  have hprob := winningProbability_nonneg E d n θ
  have hprob1 := winningProbability_le_one E d n θ
  change _ ≤ transactionProfit E n (d n) θ * winningProbability E d n θ * E.h θ
  rw [hd, raiseSurplus_profit]
  unfold pooledBound
  by_cases hs : 0 ≤ transactionProfit E n m θ
  · have he' := he θ ⟨hθ,hs⟩
    have hprofit : transactionProfit E n p θ = transactionProfit E n m θ := by
      unfold transactionProfit
      rw [he'.1,he'.2]
    have hsurplus : surplus E p.val θ = surplus E m.val θ := by
      unfold surplus
      rw [he'.1,he'.2]
    have hw : winningProbability E d n θ = 1 := by
      apply wins_alone_of_strict
      intro j hj
      change surplus E ((deviate s n (raiseSurplus E p ε)) j).val θ <
        surplus E ((deviate s n (raiseSurplus E p ε)) n).val θ
      rw [deviate_other s n j _ hj, deviate_self, raiseSurplus_utility, hsurplus]
      linarith only [hm θ hθ j,hε]
    rw [max_eq_right hs,hprofit,hw,mul_one]
    ring_nf <;> exact le_rfl
  · rw [max_eq_left (le_of_not_ge hs),zero_mul]
    have h : -ε ≤ (transactionProfit E n p θ - ε) * winningProbability E d n θ := by
      have h1 := mul_nonneg (hp θ hθ) hprob
      have h2 := mul_le_mul_of_nonneg_left hprob1 hε.le
      nlinarith only [h1,h2]
    have h' := mul_le_mul_of_nonneg_right h (hh θ hθ).le
    linarith only [h']

/-- Nash dominates the positive part of the pooled profit integral,
by the author's epsilon deviation. -/
theorem nash_dominates_pooledBound {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (m : Strategy E) (hne : IsNash E s)
    (hm : ∀ θ ∈ typeSet, ∀ j, surplus E (s j).val θ ≤ surplus E m.val θ)
    (hV : ContinuousOn (combinedValue E n) actionSet)
    (hc : ContinuousOn E.h typeSet) (hh : ∀ θ ∈ typeSet, 0 < E.h θ) :
    (∫ θ in (0 : ℝ)..1, pooledBound E n m θ) ≤ expectedProfit E s n := by
  obtain ⟨p,hp,he⟩ := exists_pruned_strategy E n m hV
  let A := ∫ θ in (0 : ℝ)..1, pooledBound E n m θ
  let H := ∫ θ in (0 : ℝ)..1, E.h θ
  have hI := pooledBound_integrable E n m hV hc
  have hH : IntervalIntegrable E.h volume 0 1 :=
    hc.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hεbound (ε : ℝ) (hε : 0 < ε) : A - ε * H ≤ expectedProfit E s n := by
    have hi := hI.sub (hH.const_mul ε)
    have hj := profitIntegrable_of_continuous E (deviate s n (raiseSurplus E p ε)) n hV hc
    have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hi hj (fun θ hθ => pooled_deviation_bound E s n m p hm hp he hh ε hε θ hθ)
    rw [intervalIntegral.integral_sub hI (hH.const_mul ε),
      intervalIntegral.integral_const_mul] at hle
    exact hle.trans (hne n (raiseSurplus E p ε))
  by_contra hn
  have hgap : 0 < A - expectedProfit E s n := sub_pos.mpr (lt_of_not_ge hn)
  let ε := (A - expectedProfit E s n) / (2 * (|H| + 1))
  have hd : 0 < 2 * (|H| + 1) := by positivity
  have heps : 0 < ε := div_pos hgap hd
  have hEq : ε * (2 * (|H| + 1)) = A - expectedProfit E s n :=
    div_mul_cancel₀ _ (ne_of_gt hd)
  have hsmall : ε * H < A - expectedProfit E s n := by
    rw [← hEq]
    apply mul_lt_mul_of_pos_left _ heps
    have h := le_abs_self H
    have h' := abs_nonneg H
    linarith
  linarith only [hεbound ε heps,hsmall]

/-- At every type, the pooled positive-profit bound dominates the
incumbent expected transaction profit. Strict domination occurs
when a distinct firm wins and could be imitated profitably. -/
theorem pooledBound_comparison {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (m : Strategy E)
    (hm : ∀ θ ∈ typeSet, ∀ j ∈ winningFirms E s θ,
      contractProfit E n (contractOf E (s j) θ) ≤ transactionProfit E n m θ)
    (hh : ∀ θ ∈ typeSet, 0 < E.h θ)
    (θ : ℝ) (hθ : θ ∈ typeSet) :
    profitIntegrand E s n θ ≤ pooledBound E n m θ ∧
    (∀ j : Fin N, n ≠ j → j ∈ winningFirms E s θ →
      0 < contractProfit E n (contractOf E (s j) θ) →
      profitIntegrand E s n θ < pooledBound E n m θ) := by
  let P := max 0 (transactionProfit E n m θ)
  let w := winningProbability E s n θ
  have hw := winningProbability_nonneg E s n θ
  have hw1 := winningProbability_le_one E s n θ
  have hp : 0 ≤ P := le_max_left _ _
  have hle : transactionProfit E n (s n) θ * w ≤ P * w := by
    by_cases hn : n ∈ winningFirms E s θ
    · have h := hm θ hθ n hn
      rw [contractOf_profit] at h
      exact mul_le_mul_of_nonneg_right (h.trans (le_max_right _ _)) hw
    · have hz : w = 0 := by simp [w,winningProbability,hn]
      simp [hz]
  constructor
  · change transactionProfit E n (s n) θ * w * E.h θ ≤ P * E.h θ
    apply mul_le_mul_of_nonneg_right _ (hh θ hθ).le
    exact hle.trans (by simpa using mul_le_mul_of_nonneg_left hw1 hp)
  · intro j hne hj hpos
    have hP : 0 < P := hpos.trans_le ((hm θ hθ j hj).trans (le_max_right _ _))
    have hlt : w < 1 := winProbability_lt_one_of_rival E s n j θ hne hj
    change transactionProfit E n (s n) θ * w * E.h θ < P * E.h θ
    apply mul_lt_mul_of_pos_right _ (hh θ hθ)
    exact hle.trans_lt (by simpa using mul_lt_mul_of_pos_left hlt hP)

theorem nash_noPoachingAE {N : ℕ} (E : Environment N) (s : Profile E)
    (hne : IsNash E s)
    (hV : ∀ n, ContinuousOn (combinedValue E n) actionSet)
    (hc : ContinuousOn E.h typeSet) (hh : ∀ θ ∈ typeSet, 0 < E.h θ) :
    NoPoachingAE E s := by
  have heach (n : Fin N) : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1),
      ∀ j : Fin N, n ≠ j → j ∈ winningFirms E s θ →
        contractProfit E n (contractOf E (s j) θ) ≤ 0 := by
    obtain ⟨m,hm⟩ := exists_pooled_strategy E s n
    have hdom := nash_dominates_pooledBound E s n m hne
      (fun θ hθ => (hm θ hθ).1) (hV n) hc hh
    have hcmp (θ : ℝ) (hθ : θ ∈ typeSet) :=
      pooledBound_comparison E s n m (fun r hr => (hm r hr).2.2) hh θ hθ
    have hle : profitIntegrand E s n ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        pooledBound E n m :=
      ae_restrict_of_forall_mem measurableSet_Ioc
        (fun θ hθ => (hcmp θ ⟨hθ.1.le,hθ.2⟩).1)
    have hz : volume.restrict (Ioc (0 : ℝ) 1)
        {θ | profitIntegrand E s n θ < pooledBound E n m θ} = 0 := by
      by_contra hn
      have hstrict := intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
        (by norm_num : (0 : ℝ) ≤ 1) (profitIntegrable_of_continuous E s n (hV n) hc)
        (pooledBound_integrable E n m (hV n) hc) hle hn
      exact (not_lt_of_ge hdom) hstrict
    have hae : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1),
        ¬ profitIntegrand E s n θ < pooledBound E n m θ := by
      rw [ae_iff]
      simpa only [not_not] using hz
    filter_upwards [hae,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with θ hθ hx
    intro j hne' hj
    by_contra hn
    exact hθ ((hcmp θ ⟨hx.1.le,hx.2⟩).2 j hne' hj (lt_of_not_ge hn))
  unfold NoPoachingAE
  exact ae_all_iff.2 heach

end
end ChadeSwinkels2021

#print axioms ChadeSwinkels2021.winningFirms_nonempty
#print axioms ChadeSwinkels2021.exists_bestWinningContract
#print axioms ChadeSwinkels2021.exists_pooled_strategy
#print axioms ChadeSwinkels2021.raiseSurplus_utility
#print axioms ChadeSwinkels2021.raiseSurplus_profit
#print axioms ChadeSwinkels2021.wins_alone_of_strict
#print axioms ChadeSwinkels2021.winProbability_lt_one_of_rival
#print axioms ChadeSwinkels2021.pooledBound_integrable
#print axioms ChadeSwinkels2021.pooled_deviation_bound
#print axioms ChadeSwinkels2021.nash_dominates_pooledBound
#print axioms ChadeSwinkels2021.pooledBound_comparison
#print axioms ChadeSwinkels2021.nash_noPoachingAE
