
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Primitives
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Module 02: Economic Assumptions

Bergemann, Bonatti and Smolin (2026).
Menu Pricing of Large Language Models.
arXiv:2502.07736v2.

Source: Section 2.1, p. 4.

This module defines restrictions on the mathematical
primitives. Derived theorems belong in Lemmas.lean.
-/

namespace BBS2026

noncomputable section

/-! ## Supporting Mathematical Constructions -/

/-- Coordinatewise ordering of token vectors. -/
def TokenLE {n : ℕ}
    (x y : TokenVector n) : Prop :=
  ∀ j, x.val j ≤ y.val j

/-- Scalar multiplication preserving nonnegativity. -/
def scaleTokens {n : ℕ}
    (r : ℝ) (hr : 0 ≤ r)
    (x : TokenVector n) : TokenVector n :=
  ⟨fun j => r * x.val j,
    fun j => mul_nonneg hr (x.property j)⟩

/-- Nonnegative linear combination of token vectors. -/
def mixTokens {n : ℕ}
    (a b : ℝ)
    (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (x y : TokenVector n) : TokenVector n :=
  ⟨fun j => a * x.val j + b * y.val j,
    fun j => add_nonneg
      (mul_nonneg ha (x.property j))
      (mul_nonneg hb (y.property j))⟩

/-! ## Economic Assumptions -/

/-- BBS2026-A01: Returns-to-scale parameter.
    Source: Section 2.1, p. 4. -/
def ValidSigma (σ : ℝ) : Prop :=
  0 < σ ∧ σ < 1

/-- BBS2026-A02: Nonnegative technology.
    Source: Section 2.1, pp. 4–5. -/
def NonnegativeTechnology {n : ℕ}
    (f : TokenVector n → ℝ) : Prop :=
  ∀ x, 0 ≤ f x

/-- BBS2026-A03: Weakly increasing technology.
    Source: Section 2.1, pp. 4–5. -/
def MonotoneTechnology {n : ℕ}
    (f : TokenVector n → ℝ) : Prop :=
  ∀ x y, TokenLE x y → f x ≤ f y

/-- BBS2026-A04: Homogeneity of degree σ.
    Source: Section 2.1, p. 4. -/
def HomogeneousInference {J : ℕ}
    (Ψ : InferenceTechnology J)
    (σ : ℝ) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r) (x : TokenVector J),
    Ψ (scaleTokens r (le_of_lt hr) x) =
      Real.rpow r σ * Ψ x

/-- BBS2026-A05: Strict concavity of technology.
    Source: Section 2.1, p. 4. -/
def StrictlyConcaveTechnology {n : ℕ}
    (f : TokenVector n → ℝ) : Prop :=
  ∀ (x y : TokenVector n), x ≠ y →
    ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      a + b = 1 →
      a * f x + b * f y <
        f (mixTokens a b
          (le_of_lt ha) (le_of_lt hb) x y)

end

end BBS2026

-- Verification of assumption declarations

#check BBS2026.ValidSigma
#check BBS2026.NonnegativeTechnology
#check BBS2026.MonotoneTechnology
#check BBS2026.HomogeneousInference
#check BBS2026.StrictlyConcaveTechnology
