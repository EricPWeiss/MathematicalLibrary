import MathematicalLibrary.Papers.ChadeSwinkels2021.Menus

/-!
# REP — Section 3, p. 1272
The basic game is exclusive (one firm wins) with uniform tie breaking.
No outside option, capacity constraint or rival-contingent menu is added.
This is a definition batch only: measurability and integrability of
profit, equivalence to the surplus-menu game and equilibrium existence
remain proof obligations. The Bochner integral is total in Lean; do not
use its value for nonintegrable profiles as an economic payoff.
-/

open MeasureTheory
open scoped BigOperators

namespace ChadeSwinkels2021
noncomputable section

def Strategy {N : ℕ} (E : Environment N) :=
  {m : Menu // Feasible m ∧ IsIC E m}

def Profile {N : ℕ} (E : Environment N) := Fin N → Strategy E

def winningFirms {N : ℕ} (E : Environment N) (s : Profile E) (θ : ℝ) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun n => ∀ j, surplus E (s j).val θ ≤ surplus E (s n).val θ)

def winningProbability {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (θ : ℝ) : ℝ := by
  classical
  exact if n ∈ winningFirms E s θ then 1 / ((winningFirms E s θ).card : ℝ) else 0

def profitIntegrand {N : ℕ} (E : Environment N) (s : Profile E)
    (n : Fin N) (θ : ℝ) : ℝ :=
  firmPayoff E n ((s n).val.action θ) ((s n).val.transfer θ) *
    winningProbability E s n θ * E.h θ

def ProfitIntegrable {N : ℕ} (E : Environment N) (s : Profile E) (n : Fin N) : Prop :=
  IntervalIntegrable (profitIntegrand E s n) volume 0 1

def expectedProfit {N : ℕ} (E : Environment N) (s : Profile E) (n : Fin N) : ℝ :=
  ∫ θ in (0 : ℝ)..1, profitIntegrand E s n θ

def deviate {N : ℕ} {E : Environment N} (s : Profile E)
    (n : Fin N) (m : Strategy E) : Profile E :=
  fun j => if j = n then m else s j

/-- The source Nash inequality; its use presupposes well-defined
economic profit for every strategy profile, to be proved separately. -/
def IsNash {N : ℕ} (E : Environment N) (s : Profile E) : Prop :=
  ∀ n (m : Strategy E), expectedProfit E (deviate s n m) n ≤ expectedProfit E s n

theorem deviate_self {N : ℕ} {E : Environment N} (s : Profile E)
    (n : Fin N) (m : Strategy E) : deviate s n m n = m := by
  simp [deviate]

theorem deviate_other {N : ℕ} {E : Environment N} (s : Profile E)
    (n j : Fin N) (m : Strategy E) (h : j ≠ n) : deviate s n m j = s j := by
  simp [deviate, h]

end
end ChadeSwinkels2021

#print axioms ChadeSwinkels2021.deviate_self
#print axioms ChadeSwinkels2021.deviate_other
