
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Primitives
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Module 02: Economic Assumptions

Bergemann, Bonatti and Smolin (2026).
Menu Pricing of Large Language Models.
arXiv:2502.07736v2.

Source: Section 2.1, p. 4.

This module introduces restrictions on the primitives
without changing their underlying mathematical types.
-/

namespace BBS2026

noncomputable section

/-- BBS2026-A01: Returns-to-scale parameter. -/
def ValidSigma (σ : ℝ) : Prop :=
  0 < σ ∧ σ < 1

/-- BBS2026-A02: Nonnegative technology. -/
def NonnegativeTechnology {n : ℕ}
    (f : TokenVector n → ℝ) : Prop :=
  ∀ x, 0 ≤ f x

/-- Coordinatewise ordering of token vectors. -/
def TokenLE {n : ℕ}
    (x y : TokenVector n) : Prop :=
  ∀ j, x.val j ≤ y.val j

/-- BBS2026-A03: Weakly increasing technology. -/
def MonotoneTechnology {n : ℕ}
    (f : TokenVector n → ℝ) : Prop :=
  ∀ x y, TokenLE x y → f x ≤ f y

/-- Scalar multiplication preserving nonnegativity. -/
def scaleTokens {n : ℕ}
    (r : ℝ) (hr : 0 ≤ r)
    (x : TokenVector n) : TokenVector n :=
  ⟨fun j => r * x.val j,
    fun j => mul_nonneg hr (x.property j)⟩

/-- BBS2026-A04: Homogeneity of degree σ. -/
def HomogeneousInference {J : ℕ}
    (Ψ : InferenceTechnology J)
    (σ : ℝ) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r) (x : TokenVector J),
    Ψ (scaleTokens r (le_of_lt hr) x) =
      Real.rpow r σ * Ψ x

/-- BBS2026-AUX02:
    Homogeneity of inference technology implies
    homogeneity of the separable gain function
    in inference tokens.
-/
theorem gain_homogeneous_inference {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (σ : ℝ)
    (h : HomogeneousInference Ψ σ)
    (r : ℝ) (hr : 0 < r)
    (x : TokenVector J)
    (z : TokenVector K) :
    gain Ψ Φ (scaleTokens r (le_of_lt hr) x) z =
      Real.rpow r σ * gain Ψ Φ x z := by
  change Ψ (scaleTokens r (le_of_lt hr) x) * Φ z =
    Real.rpow r σ * (Ψ x * Φ z)
  rw [h r hr x, mul_assoc]

end

end BBS2026

-- Verification

#check BBS2026.ValidSigma
#check BBS2026.NonnegativeTechnology
#check BBS2026.MonotoneTechnology
#check BBS2026.HomogeneousInference
#check BBS2026.gain_homogeneous_inference

#print axioms BBS2026.gain_homogeneous_inference
