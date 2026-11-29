
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Assumptions
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Ring

/-!
# Module 08: Gradient Lemmas

Bergemann, Bonatti and Smolin (2026).
Menu Pricing of Large Language Models.
arXiv:2502.07736v2.

Sources:
- Appendix A, Proof of Proposition 1.
- Appendix A, Proof of Proposition 2.
- Footnote 15.

This module develops the gradient properties
used in the authors' first-order-condition proof.

The generalized aggregation proof based on
Jensen's inequality will be developed separately.
-/

namespace BBS2026

noncomputable section

/-! ## Ambient Vector Space -/

/-- Ambient real vector space of token vectors. -/
abbrev AmbientTokens (J : ℕ) :=
  Fin J → ℝ

/-- Extension of the inference technology to
    the ambient real vector space.

    Negative coordinates are clamped to zero.
-/
def ambientInference {J : ℕ}
    (Ψ : InferenceTechnology J)
    (x : AmbientTokens J) : ℝ :=
  Ψ (clampTokens x)

/-- Clamping commutes with nonnegative scaling. -/
theorem clampTokens_smul {J : ℕ}
    (r : ℝ)
    (hr : 0 ≤ r)
    (x : AmbientTokens J) :
    clampTokens (r • x) =
      scaleTokens r hr (clampTokens x) := by
  apply Subtype.ext
  funext j
  change max (r * x j) 0 =
    r * max (x j) 0
  by_cases hj : 0 ≤ x j
  · rw [max_eq_left (mul_nonneg hr hj),
      max_eq_left hj]
  · have hj' : x j ≤ 0 :=
      le_of_not_ge hj
    rw [max_eq_right
      (mul_nonpos_of_nonneg_of_nonpos hr hj'),
      max_eq_right hj', mul_zero]

/-! ## Homogeneity of the Ambient Extension -/

/-- BBS2026-AUX28:
    Homogeneity of the inference technology
    extends to its ambient-space representation.

    Dependencies:
    - A04: Homogeneous inference technology
-/
theorem ambientInference_homogeneous
    {J : ℕ}
    (Ψ : InferenceTechnology J)
    (σ : ℝ)
    (hhom : HomogeneousInference Ψ σ)
    (r : ℝ)
    (hr : 0 < r)
    (x : AmbientTokens J) :
    ambientInference Ψ (r • x) =
      r ^ σ * ambientInference Ψ x := by
  unfold ambientInference
  rw [clampTokens_smul r hr.le x]
  exact hhom r hr (clampTokens x)

/-! ## Differential and Gradient -/

/-- Fréchet derivative of inference technology.

    The derivative is represented as a continuous
    linear map from the ambient token space to ℝ.
-/
def inferenceDifferential {J : ℕ}
    (Ψ : InferenceTechnology J)
    (x : AmbientTokens J) :
    AmbientTokens J →L[ℝ] ℝ :=
  fderiv ℝ (ambientInference Ψ) x

/-- Standard coordinate basis vector. -/
def tokenBasis {J : ℕ}
    (j : Fin J) :
    AmbientTokens J :=
  fun k => if k = j then 1 else 0

/-- Coordinate gradient of inference technology.

    Gradient component j is the differential
    applied to the j-th standard basis vector.
-/
def inferenceGradient {J : ℕ}
    (Ψ : InferenceTechnology J)
    (x : AmbientTokens J) :
    AmbientTokens J :=
  fun j =>
    inferenceDifferential Ψ x (tokenBasis j)

/-! ## Homogeneity of the Differential -/

/-- BBS2026-AUX29:
    A differentiable homogeneous inference
    technology has a differential homogeneous
    of degree σ - 1.

    Dependencies:
    - A04: Homogeneity
    - A06: Interior differentiability
    - AUX28: Ambient homogeneity
    - Chain rule
-/
theorem inferenceDifferential_homogeneous
    {J : ℕ}
    (Ψ : InferenceTechnology J)
    (σ : ℝ)
    (hhom : HomogeneousInference Ψ σ)
    (hd : DifferentiableInference Ψ)
    (r : ℝ)
    (hr : 0 < r)
    (x : AmbientTokens J)
    (hx : ∀ j, 0 < x j)
    (v : AmbientTokens J) :
    inferenceDifferential Ψ (r • x) v =
      r ^ (σ - 1) *
        inferenceDifferential Ψ x v := by
  let f : AmbientTokens J → ℝ :=
    ambientInference Ψ
  let S : AmbientTokens J →L[ℝ] AmbientTokens J :=
    r • ContinuousLinearMap.id ℝ (AmbientTokens J)
  let T : ℝ →L[ℝ] ℝ :=
    (r ^ σ) • ContinuousLinearMap.id ℝ ℝ
  have hSx : S x = r • x := by
    rfl
  have hrx : ∀ j, 0 < (r • x) j := by
    intro j
    change 0 < r * x j
    exact mul_pos hr (hx j)
  have hxD :
      HasFDerivAt f
        (inferenceDifferential Ψ x) x :=
    (hd x hx).hasFDerivAt
  have hrxD :
      HasFDerivAt f
        (inferenceDifferential Ψ (r • x))
        (S x) := by
    rw [hSx]
    exact (hd (r • x) hrx).hasFDerivAt
  have hSD :
      HasFDerivAt
        (S : AmbientTokens J → AmbientTokens J)
        S x :=
    S.hasFDerivAt
  have hTD :
      HasFDerivAt (T : ℝ → ℝ) T (f x) :=
    T.hasFDerivAt
  have hleft := hrxD.comp x hSD
  have hright := hTD.comp x hxD
  have hfun : f ∘ S = T ∘ f := by
    funext y
    change
      ambientInference Ψ (r • y) =
        r ^ σ * ambientInference Ψ y
    exact ambientInference_homogeneous
      Ψ σ hhom r hr y
  have hmaps :
      (inferenceDifferential Ψ (r • x)).comp S =
        T.comp (inferenceDifferential Ψ x) := by
    calc
      (inferenceDifferential Ψ (r • x)).comp S =
          fderiv ℝ (f ∘ S) x :=
        hleft.fderiv.symm
      _ = fderiv ℝ (T ∘ f) x := by
        rw [hfun]
      _ = T.comp (inferenceDifferential Ψ x) :=
        hright.fderiv
  have hpoint := congrArg
    (fun L : AmbientTokens J →L[ℝ] ℝ => L v)
    hmaps
  change
    inferenceDifferential Ψ (r • x) (r • v) =
      r ^ σ * inferenceDifferential Ψ x v
    at hpoint
  rw [map_smul] at hpoint
  change
    r * inferenceDifferential Ψ (r • x) v =
      r ^ σ * inferenceDifferential Ψ x v
    at hpoint
  calc
    inferenceDifferential Ψ (r • x) v =
        (r ^ σ * inferenceDifferential Ψ x v) / r := by
      apply (eq_div_iff (ne_of_gt hr)).2
      rw [mul_comm
        (inferenceDifferential Ψ (r • x) v) r]
      exact hpoint
    _ = r ^ (σ - 1) *
        inferenceDifferential Ψ x v := by
      rw [Real.rpow_sub hr, Real.rpow_one]
      ring

/-! ## Homogeneity of the Gradient -/

/-- BBS2026-AUX30:
    The gradient of inference technology
    is homogeneous of degree σ - 1.

    This is the gradient homogeneity result
    used in the authors' proofs of
    Propositions 1 and 2.

    Dependency:
    - AUX29: Differential homogeneity
-/
theorem inferenceGradient_homogeneous
    {J : ℕ}
    (Ψ : InferenceTechnology J)
    (σ : ℝ)
    (hhom : HomogeneousInference Ψ σ)
    (hd : DifferentiableInference Ψ)
    (r : ℝ)
    (hr : 0 < r)
    (x : AmbientTokens J)
    (hx : ∀ j, 0 < x j) :
    inferenceGradient Ψ (r • x) =
      r ^ (σ - 1) • inferenceGradient Ψ x := by
  funext j
  change
    inferenceDifferential Ψ (r • x)
        (tokenBasis j) =
      r ^ (σ - 1) *
        inferenceDifferential Ψ x (tokenBasis j)
  exact inferenceDifferential_homogeneous
    Ψ σ hhom hd r hr x hx (tokenBasis j)

end

end BBS2026

-- Declaration verification

#check BBS2026.AmbientTokens
#check BBS2026.ambientInference
#check BBS2026.clampTokens_smul
#check BBS2026.ambientInference_homogeneous
#check BBS2026.inferenceDifferential
#check BBS2026.tokenBasis
#check BBS2026.inferenceGradient
#check BBS2026.inferenceDifferential_homogeneous
#check BBS2026.inferenceGradient_homogeneous

-- Axiomatic dependency audit

#print axioms BBS2026.clampTokens_smul
#print axioms BBS2026.ambientInference_homogeneous
#print axioms BBS2026.inferenceDifferential_homogeneous
#print axioms BBS2026.inferenceGradient_homogeneous
