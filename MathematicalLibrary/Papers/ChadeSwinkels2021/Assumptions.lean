import MathematicalLibrary.Papers.ChadeSwinkels2021.Primitives

/-!
# REP — Section 3, pp. 1270–1271
Each hypothesis is separately named to enable dependency audits.
Strict log concavity is stated on the positive domains of H and 1-H.
The upper derivative condition uses an eventual strict margin, allowing
a limit of minus infinity. At zero the derivative is the right derivative.
Relevance uses the first-best surplus; attainment is not silently assumed.
The source's C² condition at the endpoint and its square-root example
need a later source-fidelity audit. No equilibrium theorem is claimed here.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace ChadeSwinkels2021
noncomputable section

def ValidDistribution {N : ℕ} (E : Environment N) : Prop :=
  (∀ θ ∈ typeSet, 0 < E.h θ) ∧
  ContDiffOn ℝ 1 E.h typeSet ∧
  (∀ θ ∈ typeSet, E.H θ = ∫ r in (0 : ℝ)..θ, E.h r) ∧
  E.H 1 = 1

def StrictLogConcaveDistribution {N : ℕ} (E : Environment N) : Prop :=
  StrictConcaveOn ℝ (Ioc 0 1) (fun θ => Real.log (E.H θ)) ∧
  StrictConcaveOn ℝ (Ico 0 1) (fun θ => Real.log (1 - E.H θ))

def SmoothValues {N : ℕ} (E : Environment N) : Prop :=
  ContDiffOn ℝ 2 E.U actionSet ∧
  ∀ n, ContDiffOn ℝ 2 (E.V n) actionSet

/-- Strict increasing differences in firm index and action. -/
def StrictFirmOrdering {N : ℕ} (E : Environment N) : Prop :=
  ∀ i j : Fin N, i < j → ∀ a b : ℝ, a ∈ actionSet → b ∈ actionSet → a < b →
    E.V i b - E.V i a < E.V j b - E.V j a

def StrictlyConcaveSurplus {N : ℕ} (E : Environment N) : Prop :=
  ∀ n, StrictConcaveOn ℝ actionSet (combinedValue E n)

def LowerInteriority {N : ℕ} (E : Environment N) : Prop :=
  ∀ n, 1 / E.h 0 < derivWithin (combinedValue E n) actionSet 0

def UpperInteriority {N : ℕ} (E : Environment N) : Prop :=
  ∀ n, ∃ b : ℝ, b < -1 - 1 / E.h 1 ∧
    ∀ᶠ a in atTop, deriv (combinedValue E n) a ≤ b

def FirstBestAttained {N : ℕ} (E : Environment N) : Prop :=
  ∀ n θ, θ ∈ typeSet → ∃ a, IsFirstBest E n θ a

def FirmRelevance {N : ℕ} (E : Environment N) : Prop :=
  ∀ n, ∃ θ ∈ typeSet, ∀ m : Fin N, m ≠ n →
    firstBestSurplus E m θ < firstBestSurplus E n θ

/-- Source assumptions only, separated from derived attainment.
This is an initial transcription, not a proof of equivalence to every
regularity convention in the paper. -/
structure ModelAssumptions {N : ℕ} (E : Environment N) : Prop where
  firms_nonempty : 0 < N
  distribution : ValidDistribution E
  logConcavity : StrictLogConcaveDistribution E
  smoothness : SmoothValues E
  ordering : StrictFirmOrdering E
  concavity : StrictlyConcaveSurplus E
  lowerInteriority : LowerInteriority E
  upperInteriority : UpperInteriority E
  relevance : FirmRelevance E

theorem ordered_difference {N : ℕ} (E : Environment N)
    (h : StrictFirmOrdering E) (i j : Fin N) (hij : i < j)
    (a b : ℝ) (ha : a ∈ actionSet) (hb : b ∈ actionSet) (hab : a < b) :
    combinedValue E i b - combinedValue E i a <
      combinedValue E j b - combinedValue E j a := by
  unfold combinedValue
  linarith only [h i j hij a b ha hb hab]

end
end ChadeSwinkels2021

#print axioms ChadeSwinkels2021.ordered_difference
