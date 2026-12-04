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

The duplicate proof of the constant-deviation estimate keeps the
previous uncompiled file unchanged; it can be refactored after audit.
All new proofs pending local compilation.
-/

open Set MeasureTheory Filter
open ChadeSwinkels2021 BBSChadeSwinkels

namespace CrossingCostScreening
noncomputable section

/-- A constant contract with a positive margin that strictly beats
every rival at a positive type implies positive equilibrium profit. -/
theorem rival_surplus_bound_positiveProfit {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (hne : IsNash (bbsPrimitives κ β H h) s)
    (hβ : ∀ i, 1 < β i)
    (hc : ContinuousOn h typeSet) (hh : ∀ θ ∈ typeSet, 0 < h θ)
    (n : Fin N) (θ r u : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) 1)
    (hr : 0 ≤ r)
    (hbound : ∀ k : Fin N, k ≠ n →
      surplus (bbsPrimitives κ β H h) (s k).val θ ≤ u)
    (hstrict : u < θ * r - powerCost (κ n) (β n) r) :
    0 < expectedProfit (bbsPrimitives κ β H h) s n := by
  let E := bbsPrimitives κ β H h
  let c := powerCost (κ n) (β n) r
  change u < θ * r - c at hstrict
  let ε := (θ * r - c - u) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hstrict]
  let p := c + ε
  have hp : 0 < p - c := by dsimp [p]; linarith only [hε]
  have hmargin : θ * r - p = u + ε := by dsimp [p, ε]; ring
  let δ := min (θ / 2) (ε / (2 * (r + 1)))
  have hδ : 0 < δ :=
    lt_min (div_pos hθ.1 (by norm_num))
      (div_pos hε (by linarith only [hr]))
  have hδθ : δ ≤ θ / 2 := min_le_left _ _
  have hδeps : δ ≤ ε / (2 * (r + 1)) := min_le_right _ _
  have hδmul : δ * (2 * (r + 1)) ≤ ε :=
    (le_div_iff₀ (by linarith only [hr] : 0 < 2 * (r + 1))).1 hδeps
  have hδr : δ * r < ε := by
    have hprod : 0 ≤ δ * r := mul_nonneg hδ.le hr
    nlinarith only [hδmul,hδ,hε,hprod]
  have hθtype : θ ∈ typeSet := ⟨hθ.1.le,hθ.2⟩
  let d : Strategy E := constantStrategy E r p hr
  let z : Profile E := deviate s n d
  have hsub : Ioc (θ - δ) θ ⊆ Ioc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith only [hx.1,hδθ,hθ.1], hx.2.trans hθ.2⟩
  have hwin (x : ℝ) (hx : x ∈ Ioc (θ - δ) θ) :
      winningProbability E z n x = 1 := by
    apply wins_alone_of_strict E z n x
    intro k hk
    change surplus E (deviate s n d k).val x <
      surplus E (deviate s n d n).val x
    rw [deviate_other s n k d hk, deviate_self]
    change surplus E (s k).val x < agentPayoff E r x p
    change surplus E (s k).val x <
      agentPayoff (bbsPrimitives κ β H h) r x p
    rw [buyerPayoff_eq]
    have hx' := hsub hx
    have hmono := surplus_mono E (s k) (show x ∈ typeSet from
      ⟨hx'.1.le,hx'.2⟩) hθtype hx.2
    have hmax := hbound k hk
    have hleft : (θ - x) * r ≤ δ * r :=
      mul_le_mul_of_nonneg_right (by linarith only [hx.1]) hr
    linarith only [hmono,hmax,hleft,hδr,hmargin]
  have hfun (x : ℝ) :
      profitIntegrand E z n x = (p-c) * winningProbability E z n x * h x := by
    unfold profitIntegrand
    change firmPayoff (bbsPrimitives κ β H h) n
      ((deviate s n d n).val.action x) ((deviate s n d n).val.transfer x) *
        winningProbability E z n x * h x = _
    rw [deviate_self]
    change firmPayoff (bbsPrimitives κ β H h) n r p *
      winningProbability E z n x * h x = _
    rw [firmPayoff_eq]
  have hnonneg : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      profitIntegrand E z n := by
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro x hx
    rw [hfun]
    exact mul_nonneg (mul_nonneg hp.le (winningProbability_nonneg E z n x))
      (hh x ⟨hx.1.le,hx.2⟩).le
  have hstrictset : Ioc (θ - δ) θ ⊆
      {x | (fun _ : ℝ => (0 : ℝ)) x < profitIntegrand E z n x} := by
    intro x hx
    change 0 < profitIntegrand E z n x
    rw [hfun, hwin x hx, mul_one]
    have hx' := hsub hx
    exact mul_pos hp (hh x ⟨hx'.1.le,hx'.2⟩)
  have hmeasure : volume.restrict (Ioc (0 : ℝ) 1) (Ioc (θ - δ) θ) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub, Real.volume_Ioc]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith only [hδ]))
  have hnezero : volume.restrict (Ioc (0 : ℝ) 1)
      {x | (fun _ : ℝ => (0 : ℝ)) x < profitIntegrand E z n x} ≠ 0 := by
    intro he
    have hle := measure_mono (μ := volume.restrict (Ioc (0 : ℝ) 1)) hstrictset
    rw [he] at hle
    exact hmeasure (le_antisymm hle bot_le)
  have hi := profitIntegrable_of_continuous E z n
    (bbs_continuous_combinedValue κ β H h hβ n) hc
  have hzint : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 1 := by simp
  have hs := intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    (by norm_num : (0 : ℝ) ≤ 1) hzint hi hnonneg hnezero
  have hpos : 0 < expectedProfit E z n := by
    simpa [expectedProfit] using hs
  have hbr := hne n d
  change expectedProfit E z n ≤ expectedProfit E s n at hbr
  exact hpos.trans_le hbr


/-- If a firm uniquely wins a good positive type, the finite rival
menu set leaves strictly positive slack for a constant deviation. -/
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
    have hle := measure_mono (μ := μ) hbad
    rw [hg] at hle
    exact hpos (le_antisymm hle bot_le)
  obtain ⟨θ,hθ,hgθ⟩ := hex
  exact relevance_goodType_positiveProfit κ β H h s hne hβ hc hh
    n m hmn θ r (hsub hθ) hgθ hr (hrel θ hθ)

/-! ## The explicit relevant crossing-cost duopoly -/

def twoKappa : Fin 2 → ℝ := fun i => if i = 0 then 1 else 1/2

def twoEnvironment : Environment 2 :=
  bbsPrimitives twoKappa exampleBeta id (fun _ => 1)

theorem twoCost_zero (q : ℝ) :
    powerCost (twoKappa 0) (exampleBeta 0) q = q ^ (3 : ℕ) := by
  norm_num [twoKappa,exampleBeta,powerCost,Real.rpow_natCast]

theorem twoCost_one (q : ℝ) :
    powerCost (twoKappa 1) (exampleBeta 1) q = q ^ (2 : ℕ) / 2 := by
  norm_num [twoKappa,exampleBeta,powerCost,Real.rpow_natCast]
  <;> ring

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

#print axioms CrossingCostScreening.rival_surplus_bound_positiveProfit
#print axioms CrossingCostScreening.relevant_at_goodType_positiveProfit
#print axioms CrossingCostScreening.relevance_goodType_positiveProfit
#print axioms CrossingCostScreening.interval_relevance_positiveProfit
#print axioms CrossingCostScreening.twoCost_zero
#print axioms CrossingCostScreening.twoCost_one
#print axioms CrossingCostScreening.two_low_relevance
#print axioms CrossingCostScreening.two_high_relevance
#print axioms CrossingCostScreening.two_nash_both_positive
