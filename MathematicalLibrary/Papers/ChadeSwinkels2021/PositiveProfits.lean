import MathematicalLibrary.Papers.ChadeSwinkels2021.ProfitIntegrability

/-!
REP: supplement S1.1, Proposition 5, p. 1. The preceding compact
retained-menu construction supplies the feasible profitable deviation.
This file proves the best-response implication with the original
almost-everywhere qualification (not a pointwise PP assertion).
-/

open Set MeasureTheory Filter

namespace ChadeSwinkels2021
noncomputable section

def BestResponse {N : ℕ} (E : Environment N) (s : Profile E) (n : Fin N) : Prop :=
  ∀ m : Strategy E, expectedProfit E (deviate s n m) n ≤ expectedProfit E s n

def PositiveProfits {N : ℕ} (E : Environment N) (s : Profile E) (n : Fin N) : Prop :=
  ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1),
    n ∈ winningFirms E s θ → 0 ≤ transactionProfit E n (s n) θ

theorem winningFirms_deviate_eq {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (m : Strategy E) (θ : ℝ)
    (he : surplus E m.val θ = surplus E (s n).val θ) :
    winningFirms E (deviate s n m) θ = winningFirms E s θ := by
  classical
  have hh (j : Fin N) :
      surplus E ((deviate s n m) j).val θ = surplus E (s j).val θ := by
    by_cases hj : j = n
    · subst j
      rw [deviate_self, he]
    · rw [deviate_other s n j m hj]
  ext j
  simp only [winning_iff, hh]

theorem winningProbability_deviate_eq {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (m : Strategy E) (θ : ℝ)
    (he : surplus E m.val θ = surplus E (s n).val θ) :
    winningProbability E (deviate s n m) n θ = winningProbability E s n θ := by
  unfold winningProbability
  rw [winningFirms_deviate_eq E s n m θ he]

theorem pruned_integrand_comparison {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (m : Strategy E)
    (hp : ∀ θ ∈ typeSet, 0 ≤ transactionProfit E n m θ)
    (he : ∀ θ ∈ safeTypes E n (s n),
      m.val.action θ = (s n).val.action θ ∧ m.val.transfer θ = (s n).val.transfer θ)
    (hh : ∀ θ ∈ typeSet, 0 < E.h θ) (θ : ℝ) (hθ : θ ∈ typeSet) :
    profitIntegrand E s n θ ≤ profitIntegrand E (deviate s n m) n θ ∧
      (n ∈ winningFirms E s θ → transactionProfit E n (s n) θ < 0 →
        profitIntegrand E s n θ < profitIntegrand E (deviate s n m) n θ) := by
  have hn : 0 ≤ winningProbability E s n θ := winningProbability_nonneg E s n θ
  have hn' := winningProbability_nonneg E (deviate s n m) n θ
  have hnew : 0 ≤ profitIntegrand E (deviate s n m) n θ := by
    unfold profitIntegrand
    rw [deviate_self]
    exact mul_nonneg (mul_nonneg (hp θ hθ) hn') (hh θ hθ).le
  by_cases hs : 0 ≤ transactionProfit E n (s n) θ
  · have hm := he θ ⟨hθ,hs⟩
    have hu : surplus E m.val θ = surplus E (s n).val θ := by
      unfold surplus
      rw [hm.1, hm.2]
    have hw := winningProbability_deviate_eq E s n m θ hu
    have hEq : profitIntegrand E (deviate s n m) n θ = profitIntegrand E s n θ := by
      unfold profitIntegrand
      rw [deviate_self, hm.1, hm.2, hw]
    exact ⟨hEq.ge, fun _ h => (not_lt_of_ge hs h).elim⟩
  · have hneg : transactionProfit E n (s n) θ < 0 := lt_of_not_ge hs
    have hle : profitIntegrand E s n θ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hneg.le hn) (hh θ hθ).le
    refine ⟨hle.trans hnew, ?_⟩
    intro hw _
    have hw' := (winningProbability_pos_iff E s n θ).2 hw
    have hlt : profitIntegrand E s n θ < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hw') (hh θ hθ)
    exact hlt.trans_le hnew

theorem bestResponse_positiveProfits {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (hbr : BestResponse E s n)
    (hV : ContinuousOn (combinedValue E n) actionSet)
    (hc : ContinuousOn E.h typeSet) (hh : ∀ θ ∈ typeSet, 0 < E.h θ) :
    PositiveProfits E s n := by
  obtain ⟨m, hp, he⟩ := exists_pruned_strategy E n (s n) hV
  have hi := profitIntegrable_of_continuous E s n hV hc
  have hj := profitIntegrable_of_continuous E (deviate s n m) n hV hc
  have hcompare (θ : ℝ) (hθ : θ ∈ typeSet) :=
    pruned_integrand_comparison E s n m hp he hh θ hθ
  have hle : profitIntegrand E s n ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      profitIntegrand E (deviate s n m) n :=
    ae_restrict_of_forall_mem measurableSet_Ioc
      (fun θ hθ => (hcompare θ ⟨hθ.1.le,hθ.2⟩).1)
  have hz : volume.restrict (Ioc (0 : ℝ) 1)
      {θ | profitIntegrand E s n θ < profitIntegrand E (deviate s n m) n θ} = 0 := by
    by_contra hn
    have hstrict := intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
      (by norm_num : (0 : ℝ) ≤ 1) hi hj hle hn
    exact (not_lt_of_ge (hbr m)) hstrict
  have hae : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1),
      ¬ profitIntegrand E s n θ < profitIntegrand E (deviate s n m) n θ := by
    rw [ae_iff]
    simpa only [not_not] using hz
  unfold PositiveProfits
  filter_upwards [hae, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with θ hθ hx
  intro hw
  by_contra hn
  exact hθ ((hcompare θ ⟨hx.1.le,hx.2⟩).2 hw (lt_of_not_ge hn))

theorem nash_positiveProfits {N : ℕ} (E : Environment N) (s : Profile E)
    (hne : IsNash E s)
    (hV : ∀ n, ContinuousOn (combinedValue E n) actionSet)
    (hc : ContinuousOn E.h typeSet) (hh : ∀ θ ∈ typeSet, 0 < E.h θ) :
    ∀ n, PositiveProfits E s n :=
  fun n => bestResponse_positiveProfits E s n (hne n) (hV n) hc hh

end
end ChadeSwinkels2021

#print axioms ChadeSwinkels2021.winningFirms_deviate_eq
#print axioms ChadeSwinkels2021.winningProbability_deviate_eq
#print axioms ChadeSwinkels2021.pruned_integrand_comparison
#print axioms ChadeSwinkels2021.bestResponse_positiveProfits
#print axioms ChadeSwinkels2021.nash_positiveProfits
