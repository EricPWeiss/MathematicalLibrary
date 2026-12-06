import MathematicalLibrary.Research.CrossingCostScreening.SortingTheorem

/-!
# EXT — finite technology portfolios and ownership segmentation

Motivated by BBS (2026), Lemma 3 / Eq. (21), and CS (2021),
Sections 3, 4.1.1–3 and common ownership in Section 5.3.4.
This is a new application, not a replication of a published theorem.

One strategic owner chooses one menu; each quality is delivered by a
cheapest model in its nonempty finite portfolio. We assume exclusive
contract choice and common scalar buyer valuations; no cross-model
complementarity or technology acquisition is modeled. The dependent
family of model indices is equivalent to indexing technologies by
owner and local model identifier. No ordering between owners' cost
frontiers is assumed.

The A–B–A example concerns strict cost-efficient quality regions.
It does NOT prove existence of a Nash equilibrium occupying them,
or that the corresponding consumer-type intervals have positive mass.
All proofs below are drafts pending local compilation and axiom audits.
-/

open Set MeasureTheory Filter
open ChadeSwinkels2021 BBSChadeSwinkels

namespace CrossingCostScreening
noncomputable section

/-- Each owner has at least one technology, plus a finite number
of additional technologies. Model costs may differ across owners. -/
structure TechnologyPortfolio where
  extraModels : ℕ
  modelCost : Fin (extraModels + 1) → ℝ → ℝ

/-- Finite minimum over a nonempty family, with a recursive
definition avoiding any empty-set convention. -/
def finitePortfolioCost : (k : ℕ) → (Fin (k + 1) → ℝ → ℝ) → ℝ → ℝ
  | 0, C, q => C 0 q
  | k + 1, C, q => min (C 0 q) (finitePortfolioCost k (fun j => C j.succ) q)

def portfolioCost (P : TechnologyPortfolio) (q : ℝ) : ℝ :=
  finitePortfolioCost P.extraModels P.modelCost q

/-- Every model's cost is at least the portfolio frontier. -/
theorem finitePortfolioCost_le_model (k : ℕ)
    (C : Fin (k + 1) → ℝ → ℝ) (q : ℝ) (l : Fin (k + 1)) :
    finitePortfolioCost k C q ≤ C l q := by
  revert l
  induction k with
  | zero =>
    intro l
    have hl : l = 0 := by
      apply Fin.ext
      have hb := l.isLt
      change l.val < 1 at hb
      change l.val = 0
      omega
    subst l
    exact le_rfl
  | succ k ih =>
    intro l
    refine Fin.cases (motive := fun m => finitePortfolioCost (k + 1) C q ≤ C m q)
      ?_ (fun j => ?_) l
    · change min (C 0 q) (finitePortfolioCost k (fun j => C j.succ) q) ≤ C 0 q
      exact min_le_left _ _
    · change min (C 0 q) (finitePortfolioCost k (fun j => C j.succ) q) ≤ C j.succ q
      exact (min_le_right _ _).trans (ih (fun l => C l.succ) j)

/-- Finiteness and nonemptiness guarantee attainment. -/
theorem finitePortfolioCost_attained (k : ℕ)
    (C : Fin (k + 1) → ℝ → ℝ) (q : ℝ) :
    ∃ l : Fin (k + 1), finitePortfolioCost k C q = C l q := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    by_cases h : C 0 q ≤ finitePortfolioCost k (fun j => C j.succ) q
    · refine ⟨0, ?_⟩
      change min (C 0 q) (finitePortfolioCost k (fun j => C j.succ) q) = C 0 q
      exact min_eq_left h
    · obtain ⟨j, hj⟩ := ih (fun l => C l.succ)
      refine ⟨j.succ, ?_⟩
      change min (C 0 q) (finitePortfolioCost k (fun j => C j.succ) q) = C j.succ q
      rw [min_eq_right (le_of_not_ge h), hj]

theorem finitePortfolioCost_continuousOn (k : ℕ)
    (C : Fin (k + 1) → ℝ → ℝ) (hC : ∀ l, ContinuousOn (C l) actionSet) :
    ContinuousOn (finitePortfolioCost k C) actionSet := by
  induction k with
  | zero =>
    change ContinuousOn (C 0) actionSet
    exact hC 0
  | succ k ih =>
    change ContinuousOn (fun q => min (C 0 q)
      (finitePortfolioCost k (fun j => C j.succ) q)) actionSet
    exact (hC 0).inf (ih (fun j => C j.succ) (fun j => hC j.succ))

theorem portfolioCost_le_model (P : TechnologyPortfolio) (q : ℝ)
    (l : Fin (P.extraModels + 1)) :
    portfolioCost P q ≤ P.modelCost l q :=
  finitePortfolioCost_le_model P.extraModels P.modelCost q l

theorem portfolioCost_attained (P : TechnologyPortfolio) (q : ℝ) :
    ∃ l : Fin (P.extraModels + 1), portfolioCost P q = P.modelCost l q :=
  finitePortfolioCost_attained P.extraModels P.modelCost q

theorem portfolioCost_continuous (P : TechnologyPortfolio)
    (hC : ∀ l, ContinuousOn (P.modelCost l) actionSet) :
    ContinuousOn (portfolioCost P) actionSet :=
  finitePortfolioCost_continuousOn P.extraModels P.modelCost hC

/-- Owner-indexed scalar game. The technology index is not a player. -/
def portfolioEnvironment {N : ℕ} (P : Fin N → TechnologyPortfolio)
    (H h : ℝ → ℝ) : Environment N where
  U := fun _ => 0
  V := fun i q => -portfolioCost (P i) q
  H := H
  h := h

theorem portfolio_combinedValue_continuous {N : ℕ}
    (P : Fin N → TechnologyPortfolio) (H h : ℝ → ℝ)
    (hC : ∀ i l, ContinuousOn ((P i).modelCost l) actionSet) (i : Fin N) :
    ContinuousOn (combinedValue (portfolioEnvironment P H h) i) actionSet := by
  have he : combinedValue (portfolioEnvironment P H h) i =
      fun q => -portfolioCost (P i) q := by
    funext q
    simp [combinedValue, portfolioEnvironment]
  rw [he]
  exact (portfolioCost_continuous (P i) (hC i)).neg

/-- The AE PP and NP foundations apply to the owner-level game
even when the lower envelopes fail positive single crossing. -/
theorem portfolio_ae_goodType {N : ℕ} (P : Fin N → TechnologyPortfolio)
    (H h : ℝ → ℝ) (s : Profile (portfolioEnvironment P H h))
    (hne : IsNash (portfolioEnvironment P H h) s)
    (hC : ∀ i l, ContinuousOn ((P i).modelCost l) actionSet)
    (hc : ContinuousOn h typeSet) (hh : ∀ θ ∈ typeSet, 0 < h θ) :
    ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) 1),
      GoodType (portfolioEnvironment P H h) s θ :=
  ae_goodType_of_nash _ s hne (portfolio_combinedValue_continuous P H h hC) hc hh

theorem portfolio_cost_efficiency {N : ℕ} (P : Fin N → TechnologyPortfolio)
    (H h : ℝ → ℝ) (s : Profile (portfolioEnvironment P H h))
    (θ : ℝ) (hg : GoodType (portfolioEnvironment P H h) s θ)
    (i j : Fin N) (hi : i ∈ winningFirms (portfolioEnvironment P H h) s θ) :
    portfolioCost (P i) ((s i).val.action θ) ≤
      portfolioCost (P j) ((s i).val.action θ) := by
  have he := efficientFirm_at_goodType _ s θ hg i hi j
  change -portfolioCost (P j) ((s i).val.action θ) ≤
    -portfolioCost (P i) ((s i).val.action θ) at he
  linarith only [he]

/-- At every good type, a winning owner can implement its contract
with a model attaining the industry-wide minimum. -/
theorem portfolio_technology_efficiency {N : ℕ}
    (P : Fin N → TechnologyPortfolio) (H h : ℝ → ℝ)
    (s : Profile (portfolioEnvironment P H h))
    (θ : ℝ) (hg : GoodType (portfolioEnvironment P H h) s θ)
    (i : Fin N) (hi : i ∈ winningFirms (portfolioEnvironment P H h) s θ) :
    ∃ l : Fin ((P i).extraModels + 1),
      (P i).modelCost l ((s i).val.action θ) =
        portfolioCost (P i) ((s i).val.action θ) ∧
      ∀ (j : Fin N) (m : Fin ((P j).extraModels + 1)),
        (P i).modelCost l ((s i).val.action θ) ≤
          (P j).modelCost m ((s i).val.action θ) := by
  obtain ⟨l, hl⟩ := portfolioCost_attained (P i) ((s i).val.action θ)
  refine ⟨l, hl.symm, ?_⟩
  intro j m
  rw [← hl]
  exact (portfolio_cost_efficiency P H h s θ hg i j hi).trans
    (portfolioCost_le_model (P j) _ m)

/-- Rent ceiling uses a distinct strategic owner, not a different
model controlled by the same owner. -/
theorem portfolio_profit_bound {N : ℕ} (P : Fin N → TechnologyPortfolio)
    (H h : ℝ → ℝ) (s : Profile (portfolioEnvironment P H h))
    (θ : ℝ) (hg : GoodType (portfolioEnvironment P H h) s θ)
    (i j : Fin N) (hne : j ≠ i)
    (hi : i ∈ winningFirms (portfolioEnvironment P H h) s θ) :
    0 ≤ (s i).val.transfer θ - portfolioCost (P i) ((s i).val.action θ) ∧
    (s i).val.transfer θ - portfolioCost (P i) ((s i).val.action θ) ≤
      portfolioCost (P j) ((s i).val.action θ) -
        portfolioCost (P i) ((s i).val.action θ) := by
  have hp := transaction_profit_bound _ s θ hg i j hne hi
  unfold transactionProfit firmPayoff at hp
  change 0 ≤ -portfolioCost (P i) ((s i).val.action θ) + (s i).val.transfer θ ∧
    -portfolioCost (P i) ((s i).val.action θ) + (s i).val.transfer θ ≤
      -portfolioCost (P i) ((s i).val.action θ) -
        -portfolioCost (P j) ((s i).val.action θ) at hp
  constructor
  · linarith only [hp.1]
  · linarith only [hp.2]

/-! ## Exact two-owner, three-technology example

The polynomial costs are power costs with exponents 4, 3, 2 and
coefficients 1, 3/5, 12/25. A owns the first and third models,
B owns the second. Coefficients are illustrative, not empirical.
-/

def ownerAPortfolio : TechnologyPortfolio where
  extraModels := 1
  modelCost := fun l q => if l = 0 then q ^ (4 : ℕ) else (12/25 : ℝ) * q ^ (2 : ℕ)

def ownerBPortfolio : TechnologyPortfolio where
  extraModels := 0
  modelCost := fun _ q => (3/5 : ℝ) * q ^ (3 : ℕ)

def exampleOwnership : Fin 2 → TechnologyPortfolio :=
  fun i => if i = 0 then ownerAPortfolio else ownerBPortfolio

theorem exampleOwnership_A : exampleOwnership (0 : Fin 2) = ownerAPortfolio := by
  simp [exampleOwnership]

theorem exampleOwnership_B : exampleOwnership (1 : Fin 2) = ownerBPortfolio := by
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [exampleOwnership, h]

theorem ownerA_cost (q : ℝ) :
    portfolioCost ownerAPortfolio q = min (q ^ (4 : ℕ)) ((12/25 : ℝ) * q ^ (2 : ℕ)) := by
  first
  | rfl
  | simp [portfolioCost, finitePortfolioCost, ownerAPortfolio]

theorem ownerB_cost (q : ℝ) :
    portfolioCost ownerBPortfolio q = (3/5 : ℝ) * q ^ (3 : ℕ) := by
  rfl

/-- A is strictly cheaper exactly in two disconnected positive
quality regions. This is a cost comparison, not a Nash existence claim. -/
theorem disconnected_ownership_example (q : ℝ) (hq : 0 < q) :
    portfolioCost ownerAPortfolio q < portfolioCost ownerBPortfolio q ↔
      q < (3/5 : ℝ) ∨ (4/5 : ℝ) < q := by
  rw [ownerA_cost, ownerB_cost]
  have h1 : q ^ (4 : ℕ) < (3/5 : ℝ) * q ^ (3 : ℕ) ↔ q < (3/5 : ℝ) := by
    rw [show q ^ (4 : ℕ) = q * q ^ (3 : ℕ) by ring]
    constructor
    · intro h
      exact lt_of_mul_lt_mul_right h (pow_nonneg hq.le 3)
    · intro h
      exact mul_lt_mul_of_pos_right h (pow_pos hq 3)
  have h2 : (12/25 : ℝ) * q ^ (2 : ℕ) < (3/5 : ℝ) * q ^ (3 : ℕ) ↔
      (4/5 : ℝ) < q := by
    rw [show (3/5 : ℝ) * q ^ (3 : ℕ) = ((3/5 : ℝ) * q) * q ^ (2 : ℕ) by ring]
    have hc : ((12/25 : ℝ) * q ^ (2 : ℕ) < ((3/5 : ℝ) * q) * q ^ (2 : ℕ)) ↔
        (12/25 : ℝ) < (3/5 : ℝ) * q := by
      constructor
      · intro h
        exact lt_of_mul_lt_mul_right h (pow_nonneg hq.le 2)
      · intro h
        exact mul_lt_mul_of_pos_right h (pow_pos hq 2)
    rw [hc]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro hm
    rcases le_total (q ^ (4 : ℕ)) ((12/25 : ℝ) * q ^ (2 : ℕ)) with h | h
    · exact Or.inl (h1.mp (by simpa only [min_eq_left h] using hm))
    · exact Or.inr (h2.mp (by simpa only [min_eq_right h] using hm))
  · rintro (h | h)
    · exact lt_of_le_of_lt (min_le_left _ _) (h1.mpr h)
    · exact lt_of_le_of_lt (min_le_right _ _) (h2.mpr h)

/-- B is strictly cheaper exactly in the intermediate region. -/
theorem middle_ownership_example (q : ℝ) (hq : 0 < q) :
    portfolioCost ownerBPortfolio q < portfolioCost ownerAPortfolio q ↔
      (3/5 : ℝ) < q ∧ q < (4/5 : ℝ) := by
  rw [ownerA_cost, ownerB_cost]
  have h1 : (3/5 : ℝ) * q ^ (3 : ℕ) < q ^ (4 : ℕ) ↔ (3/5 : ℝ) < q := by
    rw [show q ^ (4 : ℕ) = q * q ^ (3 : ℕ) by ring]
    constructor
    · intro h
      exact lt_of_mul_lt_mul_right h (pow_nonneg hq.le 3)
    · intro h
      exact mul_lt_mul_of_pos_right h (pow_pos hq 3)
  have h2 : (3/5 : ℝ) * q ^ (3 : ℕ) < (12/25 : ℝ) * q ^ (2 : ℕ) ↔
      q < (4/5 : ℝ) := by
    rw [show (3/5 : ℝ) * q ^ (3 : ℕ) = ((3/5 : ℝ) * q) * q ^ (2 : ℕ) by ring]
    have hc : (((3/5 : ℝ) * q) * q ^ (2 : ℕ) < (12/25 : ℝ) * q ^ (2 : ℕ)) ↔
        (3/5 : ℝ) * q < (12/25 : ℝ) := by
      constructor
      · intro h
        exact lt_of_mul_lt_mul_right h (pow_nonneg hq.le 2)
      · intro h
        exact mul_lt_mul_of_pos_right h (pow_pos hq 2)
    rw [hc]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h
    exact ⟨h1.mp (lt_of_lt_of_le h (min_le_left _ _)),
      h2.mp (lt_of_lt_of_le h (min_le_right _ _))⟩
  · intro h
    exact lt_min (h1.mpr h.1) (h2.mpr h.2)

/-- Edge cases excluded by the strict positive-quality comparisons:
both owners cost zero at zero, and tie exactly at the two cutoffs.
Each equality is verified using rational arithmetic. -/
theorem example_boundary_cost_ties :
    portfolioCost ownerAPortfolio 0 = 0 ∧
    portfolioCost ownerBPortfolio 0 = 0 ∧
    portfolioCost ownerAPortfolio (3/5) = portfolioCost ownerBPortfolio (3/5) ∧
    portfolioCost ownerAPortfolio (4/5) = portfolioCost ownerBPortfolio (4/5) := by
  norm_num [ownerA_cost, ownerB_cost, min_def]

/-- A positive single crossing ordering of the two owners fails:
B is cheaper at 7/10, but A is cheaper at 9/10. -/
theorem ownership_singleCrossing_fails (H h : ℝ → ℝ) :
    ¬ PositiveSingleCrossing (portfolioEnvironment exampleOwnership H h) := by
  intro hsc
  have hm := (middle_ownership_example (7/10 : ℝ) (by norm_num)).2
    ⟨by norm_num, by norm_num⟩
  have ha := (disconnected_ownership_example (9/10 : ℝ) (by norm_num)).2
    (Or.inr (by norm_num))
  have hv : (portfolioEnvironment exampleOwnership H h).V 0 (7/10) ≤
      (portfolioEnvironment exampleOwnership H h).V 1 (7/10) := by
    simp only [portfolioEnvironment, exampleOwnership_A, exampleOwnership_B]
    linarith only [hm]
  have hs := hsc (0 : Fin 2) (1 : Fin 2) (by decide)
    (7/10) (9/10) (by norm_num) (by norm_num) hv
  simp only [portfolioEnvironment, exampleOwnership_A, exampleOwnership_B] at hs
  linarith only [hs, ha]

/-- The other ordering fails as well: A is cheaper at 1/2, but
B is cheaper at 7/10. This is the symmetric sign-crossing test. -/
theorem reverse_ownership_singleCrossing_fails :
    ¬ (∀ a b : ℝ, 0 < a → a < b →
      portfolioCost ownerBPortfolio a ≥ portfolioCost ownerAPortfolio a →
      portfolioCost ownerBPortfolio b > portfolioCost ownerAPortfolio b) := by
  intro hsc
  have ha := (disconnected_ownership_example (1/2 : ℝ) (by norm_num)).2
    (Or.inl (by norm_num))
  have hm := (middle_ownership_example (7/10 : ℝ) (by norm_num)).2
    ⟨by norm_num, by norm_num⟩
  exact (not_lt_of_ge hm.le) (hsc (1/2) (7/10) (by norm_num) (by norm_num) ha.le)

/-- In a Nash profile (on its good set), A cannot serve the strict
middle-cost region and B cannot serve either strict outer region.
The inequalities allow ties at the two boundary qualities. -/
theorem example_winner_A_regions (H h : ℝ → ℝ)
    (s : Profile (portfolioEnvironment exampleOwnership H h))
    (θ : ℝ) (hg : GoodType (portfolioEnvironment exampleOwnership H h) s θ)
    (hi : (0 : Fin 2) ∈ winningFirms (portfolioEnvironment exampleOwnership H h) s θ)
    (hq : 0 < (s 0).val.action θ) :
    (s 0).val.action θ ≤ (3/5 : ℝ) ∨ (4/5 : ℝ) ≤ (s 0).val.action θ := by
  have he := portfolio_cost_efficiency exampleOwnership H h s θ hg
    (0 : Fin 2) (1 : Fin 2) hi
  rw [exampleOwnership_A, exampleOwnership_B] at he
  by_cases hl : (s 0).val.action θ ≤ (3/5 : ℝ)
  · exact Or.inl hl
  · apply Or.inr
    by_contra hr
    exact (not_lt_of_ge he) ((middle_ownership_example _ hq).2
      ⟨lt_of_not_ge hl, lt_of_not_ge hr⟩)

theorem example_winner_B_regions (H h : ℝ → ℝ)
    (s : Profile (portfolioEnvironment exampleOwnership H h))
    (θ : ℝ) (hg : GoodType (portfolioEnvironment exampleOwnership H h) s θ)
    (hi : (1 : Fin 2) ∈ winningFirms (portfolioEnvironment exampleOwnership H h) s θ)
    (hq : 0 < (s 1).val.action θ) :
    (3/5 : ℝ) ≤ (s 1).val.action θ ∧ (s 1).val.action θ ≤ (4/5 : ℝ) := by
  have he := portfolio_cost_efficiency exampleOwnership H h s θ hg
    (1 : Fin 2) (0 : Fin 2) hi
  rw [exampleOwnership_B, exampleOwnership_A] at he
  constructor
  · by_contra hn
    exact (not_lt_of_ge he) ((disconnected_ownership_example _ hq).2
      (Or.inl (lt_of_not_ge hn)))
  · by_contra hn
    exact (not_lt_of_ge he) ((disconnected_ownership_example _ hq).2
      (Or.inr (lt_of_not_ge hn)))


end
end CrossingCostScreening

#print axioms CrossingCostScreening.finitePortfolioCost_le_model
#print axioms CrossingCostScreening.finitePortfolioCost_attained
#print axioms CrossingCostScreening.finitePortfolioCost_continuousOn
#print axioms CrossingCostScreening.portfolioCost_le_model
#print axioms CrossingCostScreening.portfolioCost_attained
#print axioms CrossingCostScreening.portfolioCost_continuous
#print axioms CrossingCostScreening.portfolio_combinedValue_continuous
#print axioms CrossingCostScreening.portfolio_ae_goodType
#print axioms CrossingCostScreening.portfolio_cost_efficiency
#print axioms CrossingCostScreening.portfolio_technology_efficiency
#print axioms CrossingCostScreening.portfolio_profit_bound
#print axioms CrossingCostScreening.ownerA_cost
#print axioms CrossingCostScreening.ownerB_cost
#print axioms CrossingCostScreening.disconnected_ownership_example
#print axioms CrossingCostScreening.middle_ownership_example
#print axioms CrossingCostScreening.ownership_singleCrossing_fails
#print axioms CrossingCostScreening.reverse_ownership_singleCrossing_fails
#print axioms CrossingCostScreening.example_winner_A_regions
#print axioms CrossingCostScreening.example_winner_B_regions
#print axioms CrossingCostScreening.exampleOwnership_A
#print axioms CrossingCostScreening.exampleOwnership_B
#print axioms CrossingCostScreening.example_boundary_cost_ties
