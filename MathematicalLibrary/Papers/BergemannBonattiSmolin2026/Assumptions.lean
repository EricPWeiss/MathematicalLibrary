
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Primitives
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Module 02: Economic Assumptions

Bergemann, Bonatti and Smolin (2026).
Menu Pricing of Large Language Models.
arXiv:2502.07736v2.

Source: Section 2.1, pp. 4–5, including
footnotes 2 and 3.

This module defines restrictions on the
mathematical primitives.

Derived theorems belong in Lemmas.lean.
-/

namespace BBS2026

noncomputable section

/-! ## Supporting Mathematical Constructions -/

/-- Coordinatewise ordering of token vectors. -/
def TokenLE {n : ℕ}
    (x y : TokenVector n) : Prop :=
  ∀ j, x.val j ≤ y.val j

/-- Strictly positive token coordinates. -/
def InteriorTokens {n : ℕ}
    (x : TokenVector n) : Prop :=
  ∀ j, 0 < x.val j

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

/-- Replace negative coordinates with zero.

    Supporting construction for extending a
    technology to the ambient real vector space.
-/
def clampTokens {n : ℕ}
    (x : Fin n → ℝ) : TokenVector n :=
  ⟨fun j => max (x j) 0,
    fun j => le_max_right (x j) 0⟩

/-- Replace a single token coordinate. -/
def setToken {n : ℕ}
    (x : TokenVector n)
    (j : Fin n)
    (t : ℝ)
    (ht : 0 ≤ t) : TokenVector n :=
  ⟨fun k => if k = j then t else x.val k,
    by
      intro k
      change 0 ≤ (if k = j then t else x.val k)
      by_cases hk : k = j
      · simpa only [if_pos hk] using ht
      · simpa only [if_neg hk] using x.property k⟩

/-- Technology as a function of one token coordinate,
    holding every other coordinate fixed.
-/
def inferenceSlice {J : ℕ}
    (Ψ : InferenceTechnology J)
    (x : TokenVector J)
    (j : Fin J)
    (t : ℝ) : ℝ :=
  Ψ (setToken x j (max t 0) (le_max_right t 0))

/-! ## A01–A05: Technology Restrictions -/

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

/-! ## A06: Differentiability -/

/-- BBS2026-A06: Differentiability of inference
    technology on the strictly positive orthant.

    Source: Section 2.1, p. 4.

    Formalization choice:
    Ordinary differentiability is imposed at
    interior points, not at the zero boundary.
-/
def DifferentiableInference {J : ℕ}
    (Ψ : InferenceTechnology J) : Prop :=
  ∀ (x : Fin J → ℝ),
    (∀ j, 0 < x j) →
      DifferentiableAt ℝ
        (fun y : Fin J → ℝ => Ψ (clampTokens y))
        x

/-! ## A07: Inference Inada Condition -/

/-- BBS2026-A07: Inference Inada condition.

    Source: Section 2.1, p. 4, footnote 2.

    If productivity with coordinate j set to zero
    is positive, its marginal productivity tends
    to positive infinity as that coordinate
    approaches zero from above.
-/
def InadaInference {J : ℕ}
    (Ψ : InferenceTechnology J) : Prop :=
  ∀ (x : TokenVector J) (j : Fin J),
    0 < Ψ (setToken x j 0 (le_refl 0)) →
      Filter.Eventually
        (fun t : ℝ =>
          DifferentiableAt ℝ (inferenceSlice Ψ x j) t)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) ∧
      Filter.Tendsto
        (fun t : ℝ => deriv (inferenceSlice Ψ x j) t)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        Filter.atTop

/-! ## A08: Joint Strict Concavity -/

/-- Joint strict concavity over a specified domain.

    The domain is given as a predicate on pairs
    of inference and fine-tuning vectors.
-/
def JointStrictConcavityOn {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (domain : TokenVector J → TokenVector K → Prop) :
    Prop :=
  ∀ (x₁ x₂ : TokenVector J)
    (z₁ z₂ : TokenVector K),
    domain x₁ z₁ →
    domain x₂ z₂ →
    (x₁ ≠ x₂ ∨ z₁ ≠ z₂) →
    ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      a + b = 1 →
      a * gain Ψ Φ x₁ z₁ +
        b * gain Ψ Φ x₂ z₂ <
      gain Ψ Φ
        (mixTokens a b
          (le_of_lt ha) (le_of_lt hb) x₁ x₂)
        (mixTokens a b
          (le_of_lt ha) (le_of_lt hb) z₁ z₂)

/-- BBS2026-A08-Literal:
    Joint strict concavity on the entire
    nonnegative product domain.

    Source: Section 2.1, p. 4.

    Retained for the assumption consistency audit.
-/
def JointStrictConcavityGlobal {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K) : Prop :=
  JointStrictConcavityOn Ψ Φ
    (fun _ _ => True)

/-- BBS2026-A08-Interior:

    Proposed domain-qualified interpretation of
    joint strict concavity.

    This is a formalization alternative, not an
    explicitly stated restriction in the paper.
-/
def JointStrictConcavityInterior {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K) : Prop :=
  JointStrictConcavityOn Ψ Φ
    (fun x z => InteriorTokens x ∧ InteriorTokens z)

/-! ## A09: Fine-tuning Inada Condition -/

/-- BBS2026-A09:
    Fine-tuning (1 - σ)-Inada condition.

    Source: Section 2.1, p. 4, footnote 3.

    There exists a nonzero nonnegative vector z₀
    such that Φ(r z₀) / r^(1 - σ) tends to
    positive infinity as r approaches zero
    from above.
-/
def InadaFineTuning {K : ℕ}
    (Φ : FineTuningTechnology K)
    (σ : ℝ) : Prop :=
  ∃ z₀ : TokenVector K,
    z₀ ≠ zeroTokens K ∧
    Filter.Tendsto
      (fun r : ℝ =>
        Φ (scaleTokens
          (max r 0) (le_max_right r 0) z₀) /
          Real.rpow r (1 - σ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      Filter.atTop

end

end BBS2026

-- Verification of assumption declarations

#check BBS2026.ValidSigma
#check BBS2026.NonnegativeTechnology
#check BBS2026.MonotoneTechnology
#check BBS2026.HomogeneousInference
#check BBS2026.StrictlyConcaveTechnology
#check BBS2026.DifferentiableInference
#check BBS2026.InadaInference
#check BBS2026.JointStrictConcavityOn
#check BBS2026.JointStrictConcavityGlobal
#check BBS2026.JointStrictConcavityInterior
#check BBS2026.InadaFineTuning
