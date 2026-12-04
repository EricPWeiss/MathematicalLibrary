import MathematicalLibrary.Research.CrossingCostScreening.Examples

/-!
# EXT — convexification: supporting prices and zero-profit deviations

BBS (2026), Section 5.1, Eq. (21), Proposition 5, and Section 5.2,
Proposition 6: first-best and regular monopoly maximize linear surplus
minus the minimum of the production cost functions.

The supporting-price formulation below is the affine-minorant
characterization, not a new definition of the biconjugate. At a
cost-efficient quality with a supporting price, the closed lower
convex envelope equals the cost there. A strict chord gap disproves
such contact (also directly, by convexity of any minorant).

NEW: in our exclusive menu game, a firm earning zero expected
profit cannot have a profitable constant contract strictly preferred
to the pooled incumbent utility at a positive type. We use only
feasible IC deviations, monotonicity, positive continuous density and
integrability. If ALL firms have zero expected profit, every good
positive type is first-best and admits a supporting price. We do not
assert existence of such equilibria or contact for positive-profit
equilibria. The example at the end disproves an implication from PP,
NP and pooled IC alone; it is deliberately NOT a Nash counterexample.
Draft pending local compilation and axiom audit.
-/

open Set MeasureTheory Filter
open ChadeSwinkels2021 BBSChadeSwinkels

namespace CrossingCostScreening
noncomputable section

/-- An affine function through (q,c) minorizes every technology.
When c is the minimum cost at q, this is a supporting-price certificate
for convex-envelope contact. -/
def HasCostSupport {N : ℕ} (κ β : Fin N → ℝ) (q c : ℝ) : Prop :=
  ∃ v : ℝ, ∀ (j : Fin N) (r : ℝ), 0 ≤ r →
    c + v * (r - q) ≤ powerCost (κ j) (β j) r

theorem hasCostSupport_of_linearOptimal {N : ℕ} (κ β : Fin N → ℝ)
    (q c v : ℝ)
    (hopt : ∀ (j : Fin N) (r : ℝ), 0 ≤ r →
      v * r - powerCost (κ j) (β j) r ≤ v * q - c) :
    HasCostSupport κ β q c := by
  refine ⟨v, ?_⟩
  intro j r hr
  have h := hopt j r hr
  linarith only [h]

/-- A strict midpoint chord gap excludes any affine minorant through
(q,c), independently of the valuation or virtual valuation. -/
theorem not_hasCostSupport_of_midpoint_gap {N : ℕ} (κ β : Fin N → ℝ)
    (i j : Fin N) (a b q c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hmid : a + b = 2 * q)
    (hgap : powerCost (κ i) (β i) a + powerCost (κ j) (β j) b < 2 * c) :
    ¬ HasCostSupport κ β q c := by
  rintro ⟨v, hv⟩
  have h1 := hv i a ha
  have h2 := hv j b hb
  have he : v * (a - q) + v * (b - q) = 0 := by
    calc
      _ = v * (a + b - 2 * q) := by ring
      _ = 0 := by rw [hmid]; ring
  linarith only [h1,h2,he,hgap]

/-- A chord below the realized cost gives a lower bound on the
first-best surplus loss, for EVERY consumer valuation. At least one
deterministic endpoint beats the realized contract in total surplus. -/
theorem midpoint_welfare_loss {N : ℕ} (κ β : Fin N → ℝ)
    (i j : Fin N) (a b q c θ : ℝ) (hmid : a + b = 2 * q) :
    c - (powerCost (κ i) (β i) a + powerCost (κ j) (β j) b) / 2 ≤
      max (θ * a - powerCost (κ i) (β i) a)
        (θ * b - powerCost (κ j) (β j) b) - (θ * q - c) := by
  have h1 := le_max_left (θ * a - powerCost (κ i) (β i) a)
    (θ * b - powerCost (κ j) (β j) b)
  have h2 := le_max_right (θ * a - powerCost (κ i) (β i) a)
    (θ * b - powerCost (κ j) (β j) b)
  have he : θ * a + θ * b = 2 * (θ * q) := by
    calc
      _ = θ * (a + b) := by ring
      _ = _ := by rw [hmid]; ring
  linarith only [h1,h2,he]

/-- Every constant quality-price contract is a feasible IC menu. -/
def constantStrategy {N : ℕ} (E : Environment N) (q t : ℝ)
    (hq : 0 ≤ q) : Strategy E :=
  ⟨⟨fun _ => q, fun _ => t⟩, by
    constructor
    · intro θ hθ
      exact hq
    · intro θ hθ r hr
      exact le_rfl⟩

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
  have hmargin : θ * r - p = u + ε := by
    dsimp [p, ε]
    ring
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
    have hmax : surplus E (s k).val θ ≤ u := hbound k hk
    have hleft : (θ - x) * r ≤ δ * r :=
      mul_le_mul_of_nonneg_right (by linarith only [hx.1]) hr
    nlinarith only [hmono,hmax,hleft,hδr,hmargin]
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
    have hlength : 0 < θ - (θ - δ) := by linarith only [hδ]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hlength)
  have hnezero : volume.restrict (Ioc (0 : ℝ) 1)
      {x | (fun _ : ℝ => (0 : ℝ)) x < profitIntegrand E z n x} ≠ 0 := by
    intro he
    have hle : volume.restrict (Ioc (0 : ℝ) 1) (Ioc (θ - δ) θ) ≤
        volume.restrict (Ioc (0 : ℝ) 1)
          {x | (fun _ : ℝ => (0 : ℝ)) x < profitIntegrand E z n x} :=
      measure_mono hstrictset
    rw [he] at hle
    exact hmeasure (le_antisymm hle (zero_le _))
  have hi := profitIntegrable_of_continuous E z n
    (bbs_continuous_combinedValue κ β H h hβ n) hc
  have hzint : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 1 := by simp
  have hs := intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    (by norm_num : (0 : ℝ) ≤ 1) hzint hi hnonneg hnezero
  have hpos : 0 < expectedProfit E z n := by
    change 0 < ∫ x in (0 : ℝ)..1, profitIntegrand E z n x
    simpa only [intervalIntegral.integral_zero] using hs
  have hbr := hne n d
  change expectedProfit E z n ≤ expectedProfit E s n at hbr
  exact hpos.trans_le hbr

/-- A strict improvement in pooled buyer utility by a positive-margin
constant contract implies strictly positive equilibrium profit. Strict preference
at θ > 0 persists on a nonempty interval to its left by monotonicity
of all incumbent utilities. The deviation is profitable on that
interval and never loss-making elsewhere. -/
theorem surplus_improvement_positiveProfit {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (hne : IsNash (bbsPrimitives κ β H h) s)
    (hβ : ∀ i, 1 < β i)
    (hc : ContinuousOn h typeSet) (hh : ∀ θ ∈ typeSet, 0 < h θ)
    (n j : Fin N) (θ r : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) 1)
    (hj : j ∈ winningFirms (bbsPrimitives κ β H h) s θ)
    (hr : 0 ≤ r)
    (hstrict : surplus (bbsPrimitives κ β H h) (s j).val θ <
      θ * r - powerCost (κ n) (β n) r) :
    0 < expectedProfit (bbsPrimitives κ β H h) s n := by
  apply rival_surplus_bound_positiveProfit κ β H h s hne hβ hc hh n θ r
    (surplus (bbsPrimitives κ β H h) (s j).val θ) hθ hr
  · intro k _
    exact (winning_iff _ s j θ).1 hj k
  · exact hstrict

/-- Zero expected profit precludes any strict improvement in gross
match surplus over the pooled equilibrium utility. -/
theorem zeroProfit_no_surplus_improvement {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (hne : IsNash (bbsPrimitives κ β H h) s)
    (hβ : ∀ i, 1 < β i)
    (hc : ContinuousOn h typeSet) (hh : ∀ θ ∈ typeSet, 0 < h θ)
    (n j : Fin N) (θ r : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) 1)
    (hj : j ∈ winningFirms (bbsPrimitives κ β H h) s θ)
    (hr : 0 ≤ r)
    (hz : expectedProfit (bbsPrimitives κ β H h) s n = 0) :
    θ * r - powerCost (κ n) (β n) r ≤
      surplus (bbsPrimitives κ β H h) (s j).val θ := by
  by_contra hn
  have hp := surplus_improvement_positiveProfit κ β H h s hne hβ hc hh
    n j θ r hθ hj hr (lt_of_not_ge hn)
  linarith only [hp,hz]

/-- Competitive implication of a strict chord gap: at least one of
the two alternative providers must earn strictly positive expected
profit. No full equilibrium characterization or existence assertion
is needed. The chosen contract has nonnegative incumbent profit. -/
theorem midpoint_gap_positiveProfit {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (hne : IsNash (bbsPrimitives κ β H h) s)
    (hβ : ∀ i, 1 < β i)
    (hc : ContinuousOn h typeSet) (hh : ∀ θ ∈ typeSet, 0 < h θ)
    (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) 1)
    (hg : GoodType (bbsPrimitives κ β H h) s θ)
    (k i j : Fin N) (hk : k ∈ winningFirms (bbsPrimitives κ β H h) s θ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hmid : a + b = 2 * (s k).val.action θ)
    (hgap : powerCost (κ i) (β i) a + powerCost (κ j) (β j) b <
      2 * powerCost (κ k) (β k) ((s k).val.action θ)) :
    0 < expectedProfit (bbsPrimitives κ β H h) s i ∨
    0 < expectedProfit (bbsPrimitives κ β H h) s j := by
  let q := (s k).val.action θ
  let c := powerCost (κ k) (β k) q
  let t := (s k).val.transfer θ
  have hp := hg.2.1 k hk
  unfold transactionProfit at hp
  rw [firmPayoff_eq] at hp
  change 0 ≤ t - c at hp
  have hu : surplus (bbsPrimitives κ β H h) (s k).val θ = θ * q - t :=
    buyerPayoff_eq κ β H h q θ t
  have hw := midpoint_welfare_loss κ β i j a b q c θ hmid
  change powerCost (κ i) (β i) a + powerCost (κ j) (β j) b < 2 * c at hgap
  have hstrict : surplus (bbsPrimitives κ β H h) (s k).val θ <
      max (θ * a - powerCost (κ i) (β i) a)
        (θ * b - powerCost (κ j) (β j) b) := by
    rw [hu]
    linarith only [hp,hw,hgap]
  rcases le_total (θ * a - powerCost (κ i) (β i) a)
      (θ * b - powerCost (κ j) (β j) b) with hle | hle
  · rw [max_eq_right hle] at hstrict
    exact Or.inr (surplus_improvement_positiveProfit κ β H h s hne hβ hc hh
      j k θ b hθ hk hb hstrict)
  · rw [max_eq_left hle] at hstrict
    exact Or.inl (surplus_improvement_positiveProfit κ β H h s hne hβ hc hh
      i k θ a hθ hk ha hstrict)

/-- A genuine conditional Nash convexification theorem. If all firms
earn zero expected profit, every winning contract at a good positive
type is cost-priced and maximizes first-best surplus across all firms.
The supporting price is the actual consumer valuation. -/
theorem zeroIndustryProfit_costSupport {N : ℕ} (κ β : Fin N → ℝ)
    (H h : ℝ → ℝ) (s : Profile (bbsPrimitives κ β H h))
    (hne : IsNash (bbsPrimitives κ β H h) s)
    (hβ : ∀ i, 1 < β i)
    (hc : ContinuousOn h typeSet) (hh : ∀ θ ∈ typeSet, 0 < h θ)
    (hz : ∀ i, expectedProfit (bbsPrimitives κ β H h) s i = 0)
    (θ : ℝ) (hθ : θ ∈ Ioc (0 : ℝ) 1)
    (hg : GoodType (bbsPrimitives κ β H h) s θ)
    (i : Fin N) (hi : i ∈ winningFirms (bbsPrimitives κ β H h) s θ) :
    let q := (s i).val.action θ
    let c := powerCost (κ i) (β i) q
    (s i).val.transfer θ = c ∧ HasCostSupport κ β q c := by
  dsimp only
  let q := (s i).val.action θ
  let c := powerCost (κ i) (β i) q
  let t := (s i).val.transfer θ
  change t = c ∧ HasCostSupport κ β q c
  have hq : 0 ≤ q := (s i).property.1 θ hg.1
  have hp := hg.2.1 i hi
  unfold transactionProfit at hp
  rw [firmPayoff_eq] at hp
  change 0 ≤ t - c at hp
  have hsurplus : surplus (bbsPrimitives κ β H h) (s i).val θ = θ * q - t :=
    buyerPayoff_eq κ β H h q θ t
  have hself := zeroProfit_no_surplus_improvement κ β H h s hne hβ hc hh
    i i θ q hθ hi hq (hz i)
  rw [hsurplus] at hself
  change θ * q - c ≤ θ * q - t at hself
  have ht : t = c := by linarith only [hp,hself]
  refine ⟨ht, hasCostSupport_of_linearOptimal κ β q c θ ?_⟩
  intro j r hr
  have hj := zeroProfit_no_surplus_improvement κ β H h s hne hβ hc hh
    j i θ r hθ hi hr (hz j)
  rw [hsurplus, ht] at hj
  exact hj

/-! ## Explicit obstruction to inferring convexification from PP/NP/IC -/

def gapEnvironment : Environment 2 :=
  bbsPrimitives exampleKappa exampleBeta id (fun _ => 1)

def gapProfile : Profile gapEnvironment :=
  fun _ => constantStrategy gapEnvironment 1 1 (by norm_num)

theorem gapProfile_transactionProfit_zero (i j : Fin 2) (θ : ℝ) :
    transactionProfit gapEnvironment i (gapProfile j) θ = 0 := by
  unfold transactionProfit gapEnvironment
  rw [firmPayoff_eq]
  change 1 - powerCost (exampleKappa i) (exampleBeta i) 1 = 0
  simp [powerCost,exampleKappa]

theorem gapProfile_goodType (θ : ℝ) (hθ : θ ∈ typeSet) :
    GoodType gapEnvironment gapProfile θ := by
  refine ⟨hθ, ?_, ?_⟩
  · intro i hi
    simp only [gapProfile_transactionProfit_zero, le_refl]
  · intro i j hij hj
    simp only [contractOf_profit, gapProfile_transactionProfit_zero, le_refl]

theorem gapProfile_all_win (i : Fin 2) (θ : ℝ) :
    i ∈ winningFirms gapEnvironment gapProfile θ := by
  apply (winning_iff gapEnvironment gapProfile i θ).2
  intro j
  exact le_rfl

theorem example_midpoint_gap :
    ¬ HasCostSupport exampleKappa exampleBeta 1 1 := by
  apply not_hasCostSupport_of_midpoint_gap exampleKappa exampleBeta
    (0 : Fin 2) (1 : Fin 2) (3/4) (5/4) 1 1
  · norm_num
  · norm_num
  · norm_num
  · have h0 : exampleBeta 0 = ((3 : ℕ) : ℝ) := by norm_num [exampleBeta]
    have h1 : exampleBeta 1 = ((2 : ℕ) : ℝ) := by norm_num [exampleBeta]
    simp only [powerCost, exampleKappa, h0, h1, Real.rpow_natCast, one_mul] <;>
      norm_num

theorem gapProfile_expectedProfit_zero (i : Fin 2) :
    expectedProfit gapEnvironment gapProfile i = 0 := by
  have he : profitIntegrand gapEnvironment gapProfile i = fun _ => 0 := by
    funext θ
    change transactionProfit gapEnvironment i (gapProfile i) θ *
      winningProbability gapEnvironment gapProfile i θ * gapEnvironment.h θ = 0
    rw [gapProfile_transactionProfit_zero, zero_mul, zero_mul]
  rw [expectedProfit, he]
  simp

/-- This profile obeys the previously proved local restrictions at
every type but does not satisfy Nash. Thus it is not a counterexample
to competitive convexification itself. -/
theorem gapProfile_not_nash : ¬ IsNash gapEnvironment gapProfile := by
  intro hn
  have hs := zeroIndustryProfit_costSupport exampleKappa exampleBeta id (fun _ => 1)
    gapProfile hn exampleBeta_gt_one continuous_const.continuousOn
    (fun θ hθ => by norm_num) gapProfile_expectedProfit_zero (1/2)
    (by constructor <;> norm_num)
    (gapProfile_goodType (1/2) (by constructor <;> norm_num))
    (0 : Fin 2) (gapProfile_all_win 0 (1/2))
  have he : powerCost (exampleKappa 0) (exampleBeta 0) 1 = 1 := by
    simp [powerCost,exampleKappa]
  apply example_midpoint_gap
  have hs' := hs.2
  change HasCostSupport exampleKappa exampleBeta 1
    (powerCost (exampleKappa 0) (exampleBeta 0) 1) at hs'
  simpa only [he] using hs'

end
end CrossingCostScreening

#print axioms CrossingCostScreening.hasCostSupport_of_linearOptimal
#print axioms CrossingCostScreening.not_hasCostSupport_of_midpoint_gap
#print axioms CrossingCostScreening.midpoint_welfare_loss
#print axioms CrossingCostScreening.rival_surplus_bound_positiveProfit
#print axioms CrossingCostScreening.surplus_improvement_positiveProfit
#print axioms CrossingCostScreening.zeroProfit_no_surplus_improvement
#print axioms CrossingCostScreening.midpoint_gap_positiveProfit
#print axioms CrossingCostScreening.zeroIndustryProfit_costSupport
#print axioms CrossingCostScreening.gapProfile_transactionProfit_zero
#print axioms CrossingCostScreening.gapProfile_goodType
#print axioms CrossingCostScreening.gapProfile_all_win
#print axioms CrossingCostScreening.example_midpoint_gap
#print axioms CrossingCostScreening.gapProfile_expectedProfit_zero
#print axioms CrossingCostScreening.gapProfile_not_nash
