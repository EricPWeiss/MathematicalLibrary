import MathematicalLibrary.Papers.ChadeSwinkels2021.Primitives

/-! REP — Section 3, p. 1271: menus in transfer and surplus coordinates.
No outside option is added: the paper's basic game is exclusive and has
no outside alternative besides the firms. The strategy is independent of
rivals' offers. Global IR is NOT a restriction on each firm's menu. -/

namespace ChadeSwinkels2021
noncomputable section

structure Menu where
  action : ℝ → ℝ
  transfer : ℝ → ℝ

def Feasible (m : Menu) : Prop :=
  ∀ θ ∈ typeSet, 0 ≤ m.action θ

def IsIC {N : ℕ} (E : Environment N) (m : Menu) : Prop :=
  ∀ θ ∈ typeSet, ∀ r ∈ typeSet,
    agentPayoff E (m.action r) θ (m.transfer r) ≤
      agentPayoff E (m.action θ) θ (m.transfer θ)

def surplus {N : ℕ} (E : Environment N) (m : Menu) (θ : ℝ) : ℝ :=
  agentPayoff E (m.action θ) θ (m.transfer θ)

def netTransfer {N : ℕ} (E : Environment N) (m : Menu) (θ : ℝ) : ℝ :=
  m.transfer θ - E.U (m.action θ)

structure SurplusMenu where
  action : ℝ → ℝ
  utility : ℝ → ℝ

def toSurplusMenu {N : ℕ} (E : Environment N) (m : Menu) : SurplusMenu :=
  ⟨m.action, surplus E m⟩

def toTransferMenu {N : ℕ} (E : Environment N) (m : SurplusMenu) : Menu :=
  ⟨m.action, fun θ => agentValue E (m.action θ) θ - m.utility θ⟩

theorem transfer_surplus_roundtrip {N : ℕ} (E : Environment N) (m : Menu) :
    toTransferMenu E (toSurplusMenu E m) = m := by
  cases m with
  | mk a t =>
    change Menu.mk a (fun θ => agentValue E (a θ) θ -
      (agentValue E (a θ) θ - t θ)) = Menu.mk a t
    congr 1
    funext θ
    ring

theorem surplus_transfer_roundtrip {N : ℕ} (E : Environment N) (m : SurplusMenu) :
    toSurplusMenu E (toTransferMenu E m) = m := by
  cases m with
  | mk a v =>
    change SurplusMenu.mk a (fun θ => agentValue E (a θ) θ -
      (agentValue E (a θ) θ - v θ)) = SurplusMenu.mk a v
    congr 1
    funext θ
    ring

theorem surplus_eq_scalar {N : ℕ} (E : Environment N) (m : Menu) (θ : ℝ) :
    surplus E m θ = θ * m.action θ - netTransfer E m θ := by
  unfold surplus agentPayoff agentValue netTransfer
  ring

end
end ChadeSwinkels2021

#print axioms ChadeSwinkels2021.transfer_surplus_roundtrip
#print axioms ChadeSwinkels2021.surplus_transfer_roundtrip
#print axioms ChadeSwinkels2021.surplus_eq_scalar
