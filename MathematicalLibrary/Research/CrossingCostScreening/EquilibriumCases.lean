import MathematicalLibrary.Research.CrossingCostScreening.Convexification

/-!
# Equilibrium case elimination under crossing costs

CS (2021), Section 4.1.1 and Appendix A.1, Proposition 2, establishes
positive equilibrium profits using firm relevance and PP. Here we adapt
that argument to our AE formulation without strict increasing
differences or lower interiority. A feasible constant-menu deviation
suffices; it must beat only rivals, not the firm's own original offer.

The explicit example C₀(q)=q³, C₁(q)=q²/2 with uniform types has strict
first-best relevance for both providers on nonempty intervals.
Consequently any pure Nash equilibrium has strictly positive expected
profit for both providers. This rules out the zero-industry-profit
branches, not equilibrium existence itself. Contact with the lower
convex envelope in the positive-profit branches remains open.

The shared constant-deviation estimate is imported from Convexification.
All new proofs pending local compilation.
-/

open Set MeasureTheory Filter
open ChadeSwinkels2021 BBSChadeSwinkels

namespace CrossingCostScreening
noncomputable section

/-- A strictly relevant firm at a good positive type has a profitable
constant deviation, whether or not it currently wins the type. -/
theorem relevant_at_goodType_positiveProfit {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (hne : IsNash (bbsPrimitives κ β H h) s)
    (hβ : ∀ i, 1 < β i)
    (hc : ContinuousOn h typeSet) (hh : ∀ θ ∈ typeSet, 0 < h θ)
    (n j : Fin N) (hjn : j ≠ n) (θ r : ℝ)
    (hθ : θ ∈ Ioc (0 : ℝ) 1)
    (hg : GoodType (bbsPrimitives κ β H h) s θ)
    (hr : 0 ≤ r)
    (hbest : ∀ k : Fin N, k ≠ n →
      surplus (bbsPrimitives κ β H h) (s k).val θ ≤
      surplus (bbsPrimitives κ β H h) (s j).val θ)
    (hrel : ∀ k : Fin N, k ≠ n → ∀ a : ℝ, 0 ≤ a →
      θ * a - powerCost (κ k) (β k) a <
      θ * r - powerCost (κ n) (β n) r) :
    0 < expectedProfit (bbsPrimitives κ β H h) s n := by
  let E := bbsPrimitives κ β H h
  by_cases hb : surplus E (s n).val θ ≤ surplus E (s j).val θ
  · have hj : j ∈ winningFirms E s θ := by
      apply (winning_iff E s j θ).2
      intro k
      by_cases hk : k = n
      · subst k
        exact hb
      · exact hbest k hk
    have hp := hg.2.1 j hj
    unfold transactionProfit at hp
    rw [firmPayoff_eq] at hp
    have ha := (s j).property.1 θ hg.1
    have hs := hrel j hjn ((s j).val.action θ) ha
    have hu : surplus E (s j).val θ =
        θ * (s j).val.action θ - (s j).val.transfer θ :=
      buyerPayoff_eq κ β H h _ _ _
    apply surplus_improvement_positiveProfit κ β H h s hne hβ hc hh
      n j θ r hθ hj hr
    rw [hu]
    linarith only [hp,hs]
  · have hn : n ∈ winningFirms E s θ := by
      apply (winning_iff E s n θ).2
      intro k
      by_cases hk : k = n
      · subst k
        exact le_rfl
      · exact (hbest k hk).trans (lt_of_not_ge hb).le
    have hp := hg.2.1 n hn
    unfold transactionProfit at hp
    rw [firmPayoff_eq] at hp
    have ha := (s n).property.1 θ hg.1
    have hu : surplus E (s n).val θ =
        θ * (s n).val.action θ - (s n).val.transfer θ :=
      buyerPayoff_eq κ β H h _ _ _
    apply rival_surplus_bound_positiveProfit κ β H h s hne hβ hc hh
      n θ ((s n).val.action θ) (surplus E (s j).val θ) hθ ha hbest
    have hs := lt_of_not_ge hb
    rw [hu] at hs
    linarith only [hp,hs]

/-- At every relevant good type a best rival exists by finiteness.
Requires at least one rival; relevance is expressed by a witnessed
strict surplus advantage over every feasible rival action. -/
theorem relevance_goodType_positiveProfit {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (hne : IsNash (bbsPrimitives κ β H h) s)
    (hβ : ∀ i, 1 < β i)
    (hc : ContinuousOn h typeSet) (hh : ∀ θ ∈ typeSet, 0 < h θ)
    (n m : Fin N) (hmn : m ≠ n) (θ r : ℝ)
    (hθ : θ ∈ Ioc (0 : ℝ) 1)
    (hg : GoodType (bbsPrimitives κ β H h) s θ)
    (hr : 0 ≤ r)
    (hrel : ∀ k : Fin N, k ≠ n → ∀ a : ℝ, 0 ≤ a →
      θ * a - powerCost (κ k) (β k) a <
      θ * r - powerCost (κ n) (β n) r) :
    0 < expectedProfit (bbsPrimitives κ β H h) s n := by
  classical
  let E := bbsPrimitives κ β H h
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image
    (Finset.univ.erase n : Finset (Fin N))
    (fun k => surplus E (s k).val θ)
    (show (Finset.univ.erase n : Finset (Fin N)).Nonempty from
      ⟨m,Finset.mem_erase.mpr ⟨hmn,Finset.mem_univ _⟩⟩)
  exact relevant_at_goodType_positiveProfit κ β H h s hne hβ hc hh n j
    (Finset.mem_erase.mp hj).1 θ r hθ hg hr
    (fun k hk => hmax k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)) hrel

/-- A nonempty interval of relevance contains a good positive type
under the previously verified almost-everywhere Nash theorem. -/
theorem interval_relevance_positiveProfit {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (hne : IsNash (bbsPrimitives κ β H h) s)
    (hβ : ∀ i, 1 < β i)
    (hc : ContinuousOn h typeSet) (hh : ∀ θ ∈ typeSet, 0 < h θ)
    (n m : Fin N) (hmn : m ≠ n) (l u r : ℝ)
    (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ 1) (hr : 0 ≤ r)
    (hrel : ∀ θ ∈ Ioc l u, ∀ k : Fin N, k ≠ n →
      ∀ a : ℝ, 0 ≤ a →
      θ * a - powerCost (κ k) (β k) a <
      θ * r - powerCost (κ n) (β n) r) :
    0 < expectedProfit (bbsPrimitives κ β H h) s n := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hg : ∀ᵐ θ ∂μ, GoodType (bbsPrimitives κ β H h) s θ :=
    ae_goodType_of_nash _ s hne
      (bbs_continuous_combinedValue κ β H h hβ) hc hh
  have hsub : Ioc l u ⊆ Ioc (0 : ℝ) 1 :=
    fun θ hθ => ⟨lt_of_le_of_lt hl hθ.1,hθ.2.trans hu⟩
  have hpos : μ (Ioc l u) ≠ 0 := by
    change volume.restrict (Ioc (0 : ℝ) 1) (Ioc l u) ≠ 0
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub, Real.volume_Ioc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlu))
  have hex : ∃ θ ∈ Ioc l u, GoodType (bbsPrimitives κ β H h) s θ := by
    by_contra hn
    have hbad : Ioc l u ⊆ {θ | ¬ GoodType (bbsPrimitives κ β H h) s θ} := by
      intro θ hθ hgθ
      exact hn ⟨θ,hθ,hgθ⟩
    rw [ae_iff] at hg
    have hle : μ (Ioc l u) ≤ μ {θ | ¬ GoodType (bbsPrimitives κ β H h) s θ} :=
      measure_mono hbad
    rw [hg] at hle
    exact hpos (le_antisymm hle (zero_le _))
  obtain ⟨θ,hθ,hgθ⟩ := hex
  exact relevance_goodType_positiveProfit κ β H h s hne hβ hc hh
    n m hmn θ r (hsub hθ) hgθ hr (hrel θ hθ)

/-! ## The explicit relevant crossing-cost duopoly -/

def twoKappa : Fin 2 → ℝ := fun i => if i = 0 then 1 else 1/2

def twoEnvironment : Environment 2 :=
  bbsPrimitives twoKappa exampleBeta id (fun _ => 1)

theorem twoCost_zero (q : ℝ) :
    powerCost (twoKappa 0) (exampleBeta 0) q = q ^ (3 : ℕ) := by
  have hb : exampleBeta 0 = ((3 : ℕ) : ℝ) := by norm_num [exampleBeta]
  rw [powerCost, hb, Real.rpow_natCast]
  norm_num [twoKappa]

theorem twoCost_one (q : ℝ) :
    powerCost (twoKappa 1) (exampleBeta 1) q = q ^ (2 : ℕ) / 2 := by
  have hb : exampleBeta 1 = ((2 : ℕ) : ℝ) := by norm_num [exampleBeta]
  rw [powerCost, hb, Real.rpow_natCast]
  norm_num [twoKappa] <;> ring

/-- Low types: the cubic technology beats every quadratic contract.
Use q=1/4, and complete the square for the rival. -/
theorem two_low_relevance (θ : ℝ) (hθ : θ ∈ Ioc (1/4 : ℝ) (13/50))
    (a : ℝ) (_ha : 0 ≤ a) :
    θ * a - powerCost (twoKappa 1) (exampleBeta 1) a <
      θ * (1/4) - powerCost (twoKappa 0) (exampleBeta 0) (1/4) := by
  rw [twoCost_one,twoCost_zero]
  have hsq := sq_nonneg (a - θ)
  have hθsq : θ ^ 2 ≤ (13/50 : ℝ) ^ 2 := by
    have hh : 0 ≤ ((13/50 : ℝ) - θ) * ((13/50 : ℝ) + θ) :=
      mul_nonneg (sub_nonneg.mpr hθ.2) (by linarith only [hθ.1])
    nlinarith only [hh]
  nlinarith only [hsq,hθsq,hθ.1]

/-- High types: the quadratic technology beats every cubic contract.
A tangent to q³ at 3/5 gives the global bound 54/125. -/
theorem two_high_relevance (θ : ℝ) (hθ : θ ∈ Ioc (19/20 : ℝ) 1)
    (a : ℝ) (ha : 0 ≤ a) :
    θ * a - powerCost (twoKappa 0) (exampleBeta 0) a <
      θ * 1 - powerCost (twoKappa 1) (exampleBeta 1) 1 := by
  rw [twoCost_zero,twoCost_one]
  have ht : 0 ≤ (a - 3/5) ^ 2 * (a + 6/5) :=
    mul_nonneg (sq_nonneg _) (by linarith only [ha])
  have hm : θ * a ≤ a := by
    calc
      θ * a ≤ 1 * a := mul_le_mul_of_nonneg_right hθ.2 ha
      _ = a := one_mul _
  nlinarith only [ht,hm,ha,hθ.1]

/-- Both providers must be profitable in every pure Nash equilibrium
of this uniform crossing-cost duopoly. No existence conclusion. -/
theorem two_nash_both_positive (s : Profile twoEnvironment)
    (hne : IsNash twoEnvironment s) :
    ∀ i, 0 < expectedProfit twoEnvironment s i := by
  have hc : ContinuousOn (fun _ : ℝ => (1 : ℝ)) typeSet :=
    continuous_const.continuousOn
  have hh : ∀ θ ∈ typeSet, (0 : ℝ) < (fun _ : ℝ => (1 : ℝ)) θ :=
    fun _ _ => by norm_num
  intro i
  fin_cases i
  · apply interval_relevance_positiveProfit twoKappa exampleBeta id (fun _ => 1)
      s hne exampleBeta_gt_one hc hh (0 : Fin 2) (1 : Fin 2)
      (by decide) (1/4) (13/50) (1/4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    intro θ hθ k hk a ha
    fin_cases k
    · exact (hk rfl).elim
    · exact two_low_relevance θ hθ a ha
  · apply interval_relevance_positiveProfit twoKappa exampleBeta id (fun _ => 1)
      s hne exampleBeta_gt_one hc hh (1 : Fin 2) (0 : Fin 2)
      (by decide) (19/20) 1 1 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    intro θ hθ k hk a ha
    fin_cases k
    · exact two_high_relevance θ hθ a ha
    · exact (hk rfl).elim

end
end CrossingCostScreening

#print axioms CrossingCostScreening.relevant_at_goodType_positiveProfit
#print axioms CrossingCostScreening.relevance_goodType_positiveProfit
#print axioms CrossingCostScreening.interval_relevance_positiveProfit
#print axioms CrossingCostScreening.twoCost_zero
#print axioms CrossingCostScreening.twoCost_one
#print axioms CrossingCostScreening.two_low_relevance
#print axioms CrossingCostScreening.two_high_relevance
#print axioms CrossingCostScreening.two_nash_both_positive
