import MathematicalLibrary.Papers.ChadeSwinkels2021.Assumptions
import MathematicalLibrary.Papers.ChadeSwinkels2021.Equilibrium

/-!
# REP — local sorting argument, Section 4.1.2–4.1.3, pp. 1273–1274
The paper's positive sorting intuition uses pooled IC, nonnegative
profits on accepted offers, no poaching, and strict supermodularity.
Here we isolate two elementary implications from that argument.
These are conditional lemmas; we have NOT established PP or NP
from Nash equilibrium, QPS/PS, the no-extraneous-offers refinement,
or the treatment of positive-measure tie intervals.
-/

namespace ChadeSwinkels2021
noncomputable section

def EfficientFirmAt {N : ℕ} (E : Environment N) (n : Fin N) (a : ℝ) : Prop :=
  ∀ j : Fin N, E.V j a ≤ E.V n a

/-- The nonnegative incumbent profit and nonpositive rival profit
at the same accepted contract imply efficient firm choice at that
action. These are pointwise PP/NP premises, not the full equilibrium
conditions (which also involve tie-breaking and null sets). -/
theorem efficientFirm_of_profit_noPoaching {N : ℕ} (E : Environment N)
    (n : Fin N) (θ a v : ℝ)
    (hp : 0 ≤ profitAtSurplus E n θ a v)
    (hnp : ∀ j : Fin N, j ≠ n → profitAtSurplus E j θ a v ≤ 0) :
    EfficientFirmAt E n a := by
  intro j
  by_cases h : j = n
  · subst j
    exact le_rfl
  · have hh := hnp j h
    unfold profitAtSurplus matchSurplus combinedValue at hp hh
    linarith only [hp, hh]

/-- Under strict increasing differences, an efficient higher firm
at a lower action and an efficient lower firm at a strictly higher
action are incompatible. Equal-action ties are deliberately not
ruled out. -/
theorem no_reversed_efficient_actions {N : ℕ} (E : Environment N)
    (ho : StrictFirmOrdering E) (i j : Fin N) (hij : i < j)
    (a b : ℝ) (ha : a ∈ actionSet) (hb : b ∈ actionSet) (hab : a < b)
    (hja : EfficientFirmAt E j a) (hib : EfficientFirmAt E i b) :
    False := by
  have h1 := hja i
  have h2 := hib j
  have h3 := ho i j hij a b ha hb hab
  linarith only [h1, h2, h3]

/-- Pooled IC across winning menus: the action assigned to a higher
type cannot be lower. Winning means maximum surplus among the
firms, so each type can deviate to the other type's contract. -/
theorem pooled_action_mono {N : ℕ} (E : Environment N) (s : Profile E)
    (i j : Fin N) (x y : ℝ) (hx : x ∈ typeSet) (hy : y ∈ typeSet)
    (hxy : x < y) (hi : i ∈ winningFirms E s x)
    (hj : j ∈ winningFirms E s y) :
    (s i).val.action x ≤ (s j).val.action y := by
  classical
  have hwinx : ∀ n : Fin N, surplus E (s n).val x ≤ surplus E (s i).val x := by
    simpa [winningFirms] using hi
  have hwiny : ∀ n : Fin N, surplus E (s n).val y ≤ surplus E (s j).val y := by
    simpa [winningFirms] using hj
  have h1 := (s j).property.2 x hx y hy
  have h2 := (s i).property.2 y hy x hx
  have hxdev : agentPayoff E ((s j).val.action y) x ((s j).val.transfer y) ≤
      agentPayoff E ((s i).val.action x) x ((s i).val.transfer x) :=
    h1.trans (hwinx j)
  have hydev : agentPayoff E ((s i).val.action x) y ((s i).val.transfer x) ≤
      agentPayoff E ((s j).val.action y) y ((s j).val.transfer y) :=
    h2.trans (hwiny i)
  unfold agentPayoff agentValue at hxdev hydev
  by_contra hn
  have hp := mul_pos (sub_pos.mpr hxy) (sub_pos.mpr (lt_of_not_ge hn))
  nlinarith only [hxdev, hydev, hp]

end
end ChadeSwinkels2021

#print axioms ChadeSwinkels2021.efficientFirm_of_profit_noPoaching
#print axioms ChadeSwinkels2021.no_reversed_efficient_actions
#print axioms ChadeSwinkels2021.pooled_action_mono
