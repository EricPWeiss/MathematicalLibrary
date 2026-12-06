import MathematicalLibrary.Papers.ChadeSwinkels2021.MenuRegularity

/-!
REP: supplement S1.1, Proposition 5, p. 1. Retain the supporting lines
associated with nonnegative-profit contracts. We take their closure in
(action, net transfer) coordinates instead of first normalizing every
subgradient at a kink. This is a technical completion of the deletion
construction: continuity preserves both the IC upper bound and the
nonnegative-profit constraint on the closure. For an empty retained
set we use a zero-profit constant menu (the source uses the first-best
menu with zero rent to the firm). This change does not require
first-best attainment. No global technological ordering is used.
-/

open Set

namespace ChadeSwinkels2021
noncomputable section

abbrev Contract := ℝ × ℝ

def contractOf {N : ℕ} (E : Environment N) (m : Strategy E) (θ : ℝ) :
    Contract := (m.val.action θ, netTransfer E m.val θ)

def contractUtility (θ : ℝ) (c : Contract) : ℝ := θ * c.1 - c.2

def contractProfit {N : ℕ} (E : Environment N) (n : Fin N) (c : Contract) : ℝ :=
  combinedValue E n c.1 + c.2

def transactionProfit {N : ℕ} (E : Environment N) (n : Fin N)
    (m : Strategy E) (θ : ℝ) : ℝ :=
  firmPayoff E n (m.val.action θ) (m.val.transfer θ)

def safeTypes {N : ℕ} (E : Environment N) (n : Fin N) (m : Strategy E) : Set ℝ :=
  {θ ∈ typeSet | 0 ≤ transactionProfit E n m θ}

def retainedContracts {N : ℕ} (E : Environment N) (n : Fin N) (m : Strategy E) :
    Set Contract := closure (contractOf E m '' safeTypes E n m)

theorem contractOf_utility {N : ℕ} (E : Environment N) (m : Strategy E) (θ : ℝ) :
    contractUtility θ (contractOf E m θ) = surplus E m.val θ :=
  (surplus_eq_scalar E m.val θ).symm

theorem contractOf_profit {N : ℕ} (E : Environment N) (n : Fin N)
    (m : Strategy E) (θ : ℝ) :
    contractProfit E n (contractOf E m θ) = transactionProfit E n m θ := by
  unfold contractProfit contractOf transactionProfit combinedValue netTransfer firmPayoff
  ring

theorem contractUtility_continuous (θ : ℝ) : Continuous (contractUtility θ) := by
  unfold contractUtility
  fun_prop

theorem contractProfit_continuousOn {N : ℕ} (E : Environment N) (n : Fin N)
    (hc : ContinuousOn (combinedValue E n) actionSet) :
    ContinuousOn (contractProfit E n) (actionSet ×ˢ (univ : Set ℝ)) := by
  unfold contractProfit
  exact (hc.comp continuous_fst.continuousOn (fun c h => h.1)).add
    continuous_snd.continuousOn

theorem retained_compact {N : ℕ} (E : Environment N) (n : Fin N) (m : Strategy E) :
    IsCompact (retainedContracts E n m) := by
  let R : Set Contract :=
    Icc 0 (m.val.action 1) ×ˢ
      Icc (-surplus E m.val 1) (m.val.action 1 - surplus E m.val 0)
  have hc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hs : contractOf E m '' safeTypes E n m ⊆ R := by
    rintro c ⟨θ, hθ, rfl⟩
    exact ⟨action_bounds E m θ hθ.1, netTransfer_bounds E m θ hθ.1⟩
  exact hc.of_isClosed_subset isClosed_closure (closure_minimal hs hc.isClosed)

theorem retained_action_nonneg {N : ℕ} (E : Environment N) (n : Fin N)
    (m : Strategy E) (c : Contract) (hc : c ∈ retainedContracts E n m) : 0 ≤ c.1 := by
  have hclosed : IsClosed {c : Contract | 0 ≤ c.1} :=
    isClosed_le continuous_const continuous_fst
  apply closure_minimal _ hclosed hc
  rintro d ⟨θ, hθ, rfl⟩
  exact m.property.1 θ hθ.1

theorem retained_profit_nonneg {N : ℕ} (E : Environment N) (n : Fin N)
    (m : Strategy E) (hV : ContinuousOn (combinedValue E n) actionSet)
    (c : Contract) (hc : c ∈ retainedContracts E n m) :
    0 ≤ contractProfit E n c := by
  let R : Set Contract := actionSet ×ˢ (univ : Set ℝ)
  have hR : IsClosed R := isClosed_Ici.prod isClosed_univ
  have hcont : ContinuousOn (contractProfit E n) R := contractProfit_continuousOn E n hV
  have hclosed : IsClosed (R ∩ contractProfit E n ⁻¹' Ici 0) :=
    hcont.preimage_isClosed_of_isClosed hR isClosed_Ici
  have hs : contractOf E m '' safeTypes E n m ⊆ R ∩ contractProfit E n ⁻¹' Ici 0 := by
    rintro d ⟨θ, hθ, rfl⟩
    refine ⟨⟨m.property.1 θ hθ.1, mem_univ _⟩, ?_⟩
    change 0 ≤ contractProfit E n (contractOf E m θ)
    rw [contractOf_profit]
    exact hθ.2
  exact (closure_minimal hs hclosed hc).2

theorem retained_utility_le {N : ℕ} (E : Environment N) (n : Fin N)
    (m : Strategy E) (θ : ℝ) (hθ : θ ∈ typeSet)
    (c : Contract) (hc : c ∈ retainedContracts E n m) :
    contractUtility θ c ≤ surplus E m.val θ := by
  have hclosed : IsClosed {c : Contract | contractUtility θ c ≤ surplus E m.val θ} :=
    isClosed_le (contractUtility_continuous θ) continuous_const
  apply closure_minimal _ hclosed hc
  rintro d ⟨r, hr, rfl⟩
  have h := supporting_line_le E m θ r hθ hr.1
  rw [surplus_eq_scalar E m.val r] at h
  change θ * m.val.action r - netTransfer E m.val r ≤ surplus E m.val θ
  linarith only [h]

theorem retained_contains_safe {N : ℕ} (E : Environment N) (n : Fin N)
    (m : Strategy E) (θ : ℝ) (hθ : θ ∈ safeTypes E n m) :
    contractOf E m θ ∈ retainedContracts E n m :=
  subset_closure ⟨θ, hθ, rfl⟩

/-- Attainment of the retained supporting-line maximum. Keep the
original contract whenever the original type's contract is safe. -/
theorem exists_retained_choice {N : ℕ} (E : Environment N) (n : Fin N)
    (m : Strategy E) (hne : (safeTypes E n m).Nonempty)
    (θ : ℝ) (hθ : θ ∈ typeSet) :
    ∃ c ∈ retainedContracts E n m,
      (∀ d ∈ retainedContracts E n m, contractUtility θ d ≤ contractUtility θ c) ∧
      (θ ∈ safeTypes E n m → c = contractOf E m θ) := by
  classical
  by_cases hs : θ ∈ safeTypes E n m
  · refine ⟨contractOf E m θ, retained_contains_safe E n m θ hs, ?_, fun _ => rfl⟩
    intro d hd
    rw [contractOf_utility]
    exact retained_utility_le E n m θ hθ d hd
  · obtain ⟨r, hr⟩ := hne
    obtain ⟨c, hc, hmax⟩ := (retained_compact E n m).exists_isMaxOn
      ⟨contractOf E m r, retained_contains_safe E n m r hr⟩
      (contractUtility_continuous θ).continuousOn
    exact ⟨c, hc, fun d hd => hmax hd, fun h => (hs h).elim⟩

def menuFromContracts (U : ℝ → ℝ) (c : ℝ → Contract) : Menu :=
  ⟨fun θ => (c θ).1, fun θ => U (c θ).1 + (c θ).2⟩

theorem menuFromContracts_utility {N : ℕ} (E : Environment N)
    (c : ℝ → Contract) (θ r : ℝ) :
    agentPayoff E ((menuFromContracts E.U c).action r) θ
        ((menuFromContracts E.U c).transfer r) = contractUtility θ (c r) := by
  unfold menuFromContracts agentPayoff agentValue contractUtility
  ring

theorem menuFromContracts_profit {N : ℕ} (E : Environment N) (n : Fin N)
    (c : ℝ → Contract) (θ : ℝ) :
    firmPayoff E n ((menuFromContracts E.U c).action θ)
      ((menuFromContracts E.U c).transfer θ) = contractProfit E n (c θ) := by
  unfold menuFromContracts firmPayoff contractProfit combinedValue
  ring

/-- The deletion construction, including attainment, for a nonempty
safe set. In contrast to an arbitrary subgradient selection, this
keeps the original contract at every safe type. -/
theorem exists_pruned_strategy_nonempty {N : ℕ} (E : Environment N) (n : Fin N)
    (m : Strategy E) (hV : ContinuousOn (combinedValue E n) actionSet)
    (hne : (safeTypes E n m).Nonempty) :
    ∃ m' : Strategy E,
      (∀ θ ∈ typeSet, 0 ≤ transactionProfit E n m' θ) ∧
      (∀ θ ∈ typeSet, surplus E m'.val θ ≤ surplus E m.val θ) ∧
      (∀ θ ∈ safeTypes E n m,
        m'.val.action θ = m.val.action θ ∧ m'.val.transfer θ = m.val.transfer θ) := by
  classical
  let cT : typeSet → Contract := fun θ =>
    Classical.choose (exists_retained_choice E n m hne θ.val θ.property)
  have hcT (θ : typeSet) := Classical.choose_spec
    (exists_retained_choice E n m hne θ.val θ.property)
  let c : ℝ → Contract := fun θ => if h : θ ∈ typeSet then cT ⟨θ,h⟩ else (0,0)
  have hc (θ : ℝ) (hθ : θ ∈ typeSet) :
      c θ ∈ retainedContracts E n m ∧
      (∀ d ∈ retainedContracts E n m, contractUtility θ d ≤ contractUtility θ (c θ)) ∧
      (θ ∈ safeTypes E n m → c θ = contractOf E m θ) := by
    simpa [c, hθ, cT] using hcT ⟨θ,hθ⟩
  let m' : Strategy E := ⟨menuFromContracts E.U c, by
    constructor
    · intro θ hθ
      exact retained_action_nonneg E n m (c θ) (hc θ hθ).1
    · intro θ hθ r hr
      rw [menuFromContracts_utility, menuFromContracts_utility]
      exact (hc θ hθ).2.1 (c r) (hc r hr).1⟩
  refine ⟨m', ?_, ?_, ?_⟩
  · intro θ hθ
    change firmPayoff E n ((menuFromContracts E.U c).action θ)
      ((menuFromContracts E.U c).transfer θ) ≥ 0
    rw [menuFromContracts_profit]
    exact retained_profit_nonneg E n m hV (c θ) (hc θ hθ).1
  · intro θ hθ
    change agentPayoff E ((menuFromContracts E.U c).action θ) θ
      ((menuFromContracts E.U c).transfer θ) ≤ surplus E m.val θ
    rw [menuFromContracts_utility]
    exact retained_utility_le E n m θ hθ (c θ) (hc θ hθ).1
  · intro θ hθ
    have he := (hc θ hθ.1).2.2 hθ
    change (c θ).1 = m.val.action θ ∧
      E.U (c θ).1 + (c θ).2 = m.val.transfer θ
    rw [he]
    unfold contractOf netTransfer
    constructor
    · rfl
    · ring

/-- A constant zero-profit menu is feasible and IC, also when the
original retained set is empty. -/
def zeroProfitStrategy {N : ℕ} (E : Environment N) (n : Fin N) : Strategy E :=
  ⟨⟨fun _ => 0, fun _ => -E.V n 0⟩,
    ⟨fun _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩⟩

theorem zeroProfitStrategy_profit {N : ℕ} (E : Environment N) (n : Fin N) (θ : ℝ) :
    transactionProfit E n (zeroProfitStrategy E n) θ = 0 := by
  simp [transactionProfit, zeroProfitStrategy, firmPayoff]

/-- Proposition 5's menu construction (including the empty-set case).
The inequality for surplus is only needed when the safe set is nonempty;
the empty-set fallback need not preserve surplus. -/
theorem exists_pruned_strategy {N : ℕ} (E : Environment N) (n : Fin N)
    (m : Strategy E) (hV : ContinuousOn (combinedValue E n) actionSet) :
    ∃ m' : Strategy E,
      (∀ θ ∈ typeSet, 0 ≤ transactionProfit E n m' θ) ∧
      (∀ θ ∈ safeTypes E n m,
        m'.val.action θ = m.val.action θ ∧ m'.val.transfer θ = m.val.transfer θ) := by
  by_cases h : (safeTypes E n m).Nonempty
  · obtain ⟨m', hp, _, he⟩ := exists_pruned_strategy_nonempty E n m hV h
    exact ⟨m', hp, he⟩
  · refine ⟨zeroProfitStrategy E n, ?_, ?_⟩
    · intro θ _
      rw [zeroProfitStrategy_profit]
    · intro θ hθ
      exact (h ⟨θ,hθ⟩).elim

end
end ChadeSwinkels2021

#print axioms ChadeSwinkels2021.contractOf_utility
#print axioms ChadeSwinkels2021.contractOf_profit
#print axioms ChadeSwinkels2021.contractUtility_continuous
#print axioms ChadeSwinkels2021.contractProfit_continuousOn
#print axioms ChadeSwinkels2021.retained_compact
#print axioms ChadeSwinkels2021.retained_action_nonneg
#print axioms ChadeSwinkels2021.retained_profit_nonneg
#print axioms ChadeSwinkels2021.retained_utility_le
#print axioms ChadeSwinkels2021.retained_contains_safe
#print axioms ChadeSwinkels2021.exists_retained_choice
#print axioms ChadeSwinkels2021.menuFromContracts_utility
#print axioms ChadeSwinkels2021.menuFromContracts_profit
#print axioms ChadeSwinkels2021.exists_pruned_strategy_nonempty
#print axioms ChadeSwinkels2021.zeroProfitStrategy_profit
#print axioms ChadeSwinkels2021.exists_pruned_strategy
