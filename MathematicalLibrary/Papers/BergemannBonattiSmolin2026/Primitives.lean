
import Mathlib.Basic.Real.Basic

/-!
# Menu Pricing of Large Language Models

Authors: Dirk Bergemann, Alessandro Bonatti, Alex Smolin.
Version: March 10, 2026.
Reference: arXiv:2502.07736v2.

## Module 01: Primitives

Source: Section 2.1, Task Environment, pp. 3–5.

This module defines the primitive mathematical objects.
Economic restrictions are introduced separately.
-/

namespace BBS2026

noncomputable section

/-- BBS2026-P01: Unit interval [0,1]. -/
abbrev UnitInterval :=
  {r : ℝ // 0 ≤ r ∧ r ≤ 1}

/-- BBS2026-P01: Task space. -/
abbrev Task := UnitInterval

/-- BBS2026-P02: Inference token classes. -/
abbrev InferenceClass (J : ℕ) := Fin J

/-- BBS2026-P03: Fine-tuning token classes. -/
abbrev FineTuningClass (K : ℕ) := Fin K

/-- BBS2026-P04/P05: Nonnegative token vectors. -/
abbrev TokenVector (n : ℕ) :=
  {x : Fin n → ℝ // ∀ j, 0 ≤ x j}

/-- BBS2026-P06: Inference technology Ψ. -/
abbrev InferenceTechnology (J : ℕ) :=
  TokenVector J → ℝ

/-- BBS2026-P07: Fine-tuning technology Φ. -/
abbrev FineTuningTechnology (K : ℕ) :=
  TokenVector K → ℝ

/-- BBS2026-P08: Buyer type.
    Source: Equation (2). -/
abbrev BuyerType := Task → UnitInterval

/-- BBS2026-P09: Task-specific inference allocation. -/
abbrev InferenceAllocation (J : ℕ) :=
  Task → TokenVector J

/-- BBS2026-P10: Strictly positive marginal costs. -/
abbrev CostVector (n : ℕ) :=
  {c : Fin n → ℝ // ∀ j, 0 < c j}

/-- BBS2026-EQ01: Multiplicatively separable gain.
    Source: Equation (1), p. 4. -/
def gain {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (x : TokenVector J)
    (z : TokenVector K) : ℝ :=
  Ψ x * Φ z

/-- BBS2026-AUX01: Definitional verification of gain. -/
theorem gain_eq {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (x : TokenVector J)
    (z : TokenVector K) :
    gain Ψ Φ x z = Ψ x * Φ z := by
  rfl

end

end BBS2026

-- Verification
#check BBS2026.Task
#check BBS2026.BuyerType
#check BBS2026.InferenceAllocation
#check BBS2026.gain

#print axioms BBS2026.gain_eq
