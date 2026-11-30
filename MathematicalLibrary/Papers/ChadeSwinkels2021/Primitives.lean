import Mathlib

/-!
# Chade–Swinkels (2021), REP — Section 3, pp. 1270–1272
DOI: 10.3982/ECTA17016, Econometrica 89(3), 1265–1311.

The primitives are independent of BBS. The firm index is Fin N, types
are in [0,1], actions are nonnegative, and transfers are real.
U is the common action-dependent part of agent value, V is the
firm-specific value before transfers, and H,h are the CDF and density.
Validity conditions are recorded separately; this record is not an
assertion that a given economy satisfies them.
-/

open Set

namespace ChadeSwinkels2021
noncomputable section

def typeSet : Set ℝ := Icc 0 1

def actionSet : Set ℝ := Ici 0

structure Environment (N : ℕ) where
  U : ℝ → ℝ
  V : Fin N → ℝ → ℝ
  H : ℝ → ℝ
  h : ℝ → ℝ

def agentValue {N : ℕ} (E : Environment N) (a θ : ℝ) : ℝ :=
  E.U a + θ * a

def agentPayoff {N : ℕ} (E : Environment N) (a θ t : ℝ) : ℝ :=
  agentValue E a θ - t

def firmPayoff {N : ℕ} (E : Environment N) (n : Fin N) (a t : ℝ) : ℝ :=
  E.V n a + t

/-- The paper's combined production value (bar V). -/
def combinedValue {N : ℕ} (E : Environment N) (n : Fin N) (a : ℝ) : ℝ :=
  E.V n a + E.U a

def matchSurplus {N : ℕ} (E : Environment N) (n : Fin N) (a θ : ℝ) : ℝ :=
  combinedValue E n a + θ * a

def profitAtSurplus {N : ℕ} (E : Environment N) (n : Fin N) (θ a v : ℝ) : ℝ :=
  matchSurplus E n a θ - v

def IsFirstBest {N : ℕ} (E : Environment N) (n : Fin N) (θ a : ℝ) : Prop :=
  a ∈ actionSet ∧ ∀ b ∈ actionSet, matchSurplus E n b θ ≤ matchSurplus E n a θ

def firstBestSurplus {N : ℕ} (E : Environment N) (n : Fin N) (θ : ℝ) : ℝ :=
  sSup ((fun a => matchSurplus E n a θ) '' actionSet)

theorem payoff_sum {N : ℕ} (E : Environment N) (n : Fin N) (a θ t : ℝ) :
    agentPayoff E a θ t + firmPayoff E n a t = matchSurplus E n a θ := by
  unfold agentPayoff agentValue firmPayoff matchSurplus combinedValue
  ring

theorem profitAtSurplus_eq {N : ℕ} (E : Environment N) (n : Fin N) (a θ t : ℝ) :
    profitAtSurplus E n θ a (agentPayoff E a θ t) = firmPayoff E n a t := by
  unfold profitAtSurplus
  linarith only [payoff_sum E n a θ t]

end
end ChadeSwinkels2021

#print axioms ChadeSwinkels2021.payoff_sum
#print axioms ChadeSwinkels2021.profitAtSurplus_eq
