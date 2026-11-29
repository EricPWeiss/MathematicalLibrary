
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.GradientLemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Module 09: Gradient Ray Lemmas

Bergemann, Bonatti and Smolin (2026).
Menu Pricing of Large Language Models.
arXiv:2502.07736v2.

Sources:
- Appendix A, Proof of Proposition 1.
- Appendix A, Proof of Proposition 2.

Research track:
PROP02 — Original first-order-condition proof.

This module establishes gradient injectivity
and the correspondence between input rays
and gradient rays.

No Jensen-based aggregation argument is used.
-/

open scoped BigOperators

namespace BBS2026

noncomputable section

/-! ## Nonnegative Ambient Domain -/

/-- Nonnegative orthant of the ambient token space. -/
def nonnegativeAmbient (J : ℕ) :
    Set (AmbientTokens J) :=
  {x | ∀ j, 0 ≤ x j}

/-- The nonnegative orthant is convex. -/
theorem nonnegativeAmbient_convex (J : ℕ) :
    Convex ℝ (nonnegativeAmbient J) := by
  intro x hx y hy a b ha hb hab
  intro j
  change 0 ≤ a * x j + b * y j
  exact add_nonneg
    (mul_nonneg ha (hx j))
    (mul_nonneg hb (hy j))

/-- BBS2026-AUX31:
    Strict concavity of inference technology
    transfers to the ambient nonnegative orthant.

    Dependency:
    - A05: Strict concavity
-/
theorem ambientInference_strictConcaveOn
    {J : ℕ}
    (Ψ : InferenceTechnology J)
    (hstrict : StrictlyConcaveTechnology Ψ) :
    StrictConcaveOn ℝ
      (nonnegativeAmbient J)
      (ambientInference Ψ) := by
  refine ⟨nonnegativeAmbient_convex J, ?_⟩
  intro x hx y hy hxy a b ha hb hab

  have hclamp_ne :
      clampTokens x ≠ clampTokens y := by
    intro h
    apply hxy
    funext j
    have hj := congrArg
      (fun z : TokenVector J => z.val j) h
    simpa [clampTokens,
      max_eq_left (hx j),
      max_eq_left (hy j)] using hj

  have hmix :
      clampTokens (a • x + b • y) =
        mixTokens a b ha.le hb.le
          (clampTokens x) (clampTokens y) := by
    apply Subtype.ext
    funext j
    change
      max (a * x j + b * y j) 0 =
        a * max (x j) 0 +
        b * max (y j) 0
    rw [max_eq_left
      (add_nonneg
        (mul_nonneg ha.le (hx j))
        (mul_nonneg hb.le (hy j))),
      max_eq_left (hx j),
      max_eq_left (hy j)]

  change
    a * Ψ (clampTokens x) +
      b * Ψ (clampTokens y) <
        Ψ (clampTokens (a • x + b • y))

  rw [hmix]

  exact hstrict
    (clampTokens x)
    (clampTokens y)
    hclamp_ne a b ha hb hab

/-! ## Strict Supporting Hyperplane -/

/-- BBS2026-AUX32:
    A differentiable strictly concave technology
    satisfies a strict supporting-hyperplane
    inequality at every interior input.

    Dependencies:
    - A05: Strict concavity
    - A06: Differentiability
    - AUX31: Ambient strict concavity

    The comparison point may lie on the boundary.
-/
theorem ambientInference_strict_support
    {J : ℕ}
    (Ψ : InferenceTechnology J)
    (hstrict : StrictlyConcaveTechnology Ψ)
    (hd : DifferentiableInference Ψ)
    (x y : AmbientTokens J)
    (hx : ∀ j, 0 < x j)
    (hy : ∀ j, 0 ≤ y j)
    (hxy : x ≠ y) :
    ambientInference Ψ y -
      ambientInference Ψ x <
        inferenceDifferential Ψ x (y - x) := by

  let path : ℝ → AmbientTokens J :=
    fun t => x + t • (y - x)

  have hpath_mem :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        path t ∈ nonnegativeAmbient J := by
    intro t ht j
    change 0 ≤ x j + t * (y j - x j)
    have heq :
        x j + t * (y j - x j) =
          (1 - t) * x j + t * y j := by
      ring
    rw [heq]
    exact add_nonneg
      (mul_nonneg
        (sub_nonneg.mpr ht.2)
        (hx j).le)
      (mul_nonneg ht.1 (hy j))

  have hpath_inj : Function.Injective path := by
    intro s t h
    by_contra hst
    apply hxy
    funext j
    have hj := congrFun h j
    change
      x j + s * (y j - x j) =
        x j + t * (y j - x j) at hj
    have hz :
        (s - t) * (y j - x j) = 0 := by
      calc
        (s - t) * (y j - x j) =
            (x j + s * (y j - x j)) -
            (x j + t * (y j - x j)) := by
          ring
        _ = 0 := sub_eq_zero.mpr hj
    exact
      (sub_eq_zero.mp
        ((mul_eq_zero.mp hz).resolve_left
          (sub_ne_zero.mpr hst))).symm

  have hsc :
      StrictConcaveOn ℝ
        (Set.Icc (0 : ℝ) 1)
        (ambientInference Ψ ∘ path) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro s hs t ht hst a b ha hb hab

    have hcombo :
        path (a • s + b • t) =
          a • path s + b • path t := by
      funext j
      change
        x j + (a * s + b * t) * (y j - x j) =
          a * (x j + s * (y j - x j)) +
          b * (x j + t * (y j - x j))
      rw [show b = 1 - a by linarith]
      ring

    change
      a • ambientInference Ψ (path s) +
        b • ambientInference Ψ (path t) <
          ambientInference Ψ
            (path (a • s + b • t))

    rw [hcombo]

    exact
      (ambientInference_strictConcaveOn
        Ψ hstrict).2
        (hpath_mem s hs)
        (hpath_mem t ht)
        (fun h => hst (hpath_inj h))
        ha hb hab

  have hpath0 : path 0 = x := by
    simp [path]

  have hpath1 : path 1 = y := by
    simp [path]

  have hpathD :
      HasDerivAt path (y - x) 0 := by
    simpa [path] using
      (((hasDerivAt_id (0 : ℝ)).smul_const
        (y - x)).const_add x)

  have hfD :
      HasFDerivAt
        (ambientInference Ψ)
        (inferenceDifferential Ψ x)
        (path 0) := by
    rw [hpath0]
    exact (hd x hx).hasFDerivAt

  have hcD :=
    hfD.comp_hasDerivAt 0 hpathD

  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    norm_num

  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    norm_num

  have hlt :=
    hsc.slope_lt_of_hasDerivAt
      h0 h1 zero_lt_one hcD

  simpa [slope, Function.comp_def,
    hpath0, hpath1] using hlt

/-! ## Gradient Coordinate Representation -/

/-- BBS2026-AUX33:
    Every ambient token vector decomposes
    into its standard coordinate basis.
-/
theorem tokenBasis_expansion
    {J : ℕ}
    (v : AmbientTokens J) :
    (∑ j : Fin J, v j • tokenBasis j) = v := by
  classical
  funext k
  simp [Finset.sum_apply, tokenBasis,
    Pi.smul_apply, smul_eq_mul, mul_ite]

/-- BBS2026-AUX34:
    The Frechet derivative equals the inner
    product with the coordinate gradient.
-/
theorem inferenceDifferential_eq_sum
    {J : ℕ}
    (Ψ : InferenceTechnology J)
    (x v : AmbientTokens J) :
    inferenceDifferential Ψ x v =
      ∑ j : Fin J,
        v j * inferenceGradient Ψ x j := by

  calc
    inferenceDifferential Ψ x v =
        inferenceDifferential Ψ x
          (∑ j : Fin J, v j • tokenBasis j) := by
      rw [tokenBasis_expansion]

    _ = ∑ j : Fin J,
        v j * inferenceGradient Ψ x j := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_smul]
      rfl

/-! ## Gradient Injectivity -/

/-- BBS2026-AUX35:
    The gradient of a differentiable strictly
    concave technology is injective on
    the strictly positive orthant.

    Dependencies:
    - AUX32: Strict supporting hyperplane
    - AUX34: Gradient coordinate representation
-/
theorem inferenceGradient_injective
    {J : ℕ}
    (Ψ : InferenceTechnology J)
    (hstrict : StrictlyConcaveTechnology Ψ)
    (hd : DifferentiableInference Ψ)
    (x y : AmbientTokens J)
    (hx : ∀ j, 0 < x j)
    (hy : ∀ j, 0 < y j)
    (hg :
      inferenceGradient Ψ x =
        inferenceGradient Ψ y) :
    x = y := by

  by_contra hxy

  have hD :
      ∀ v : AmbientTokens J,
        inferenceDifferential Ψ x v =
          inferenceDifferential Ψ y v := by
    intro v
    rw [inferenceDifferential_eq_sum Ψ x v,
      inferenceDifferential_eq_sum Ψ y v,
      hg]

  have hleft :=
    ambientInference_strict_support
      Ψ hstrict hd x y hx
      (fun j => (hy j).le) hxy

  have hright :=
    ambientInference_strict_support
      Ψ hstrict hd y x hy
      (fun j => (hx j).le) (Ne.symm hxy)

  rw [map_sub, hD y, hD x] at hleft
  rw [map_sub] at hright

  linarith

/-! ## Gradient Ray Correspondence -/

/-- BBS2026-AUX36:
    Proportional gradients imply proportional
    input vectors.

    If gradient(x) = c gradient(y), c > 0,

    then x = c^(1/(σ-1)) y.

    Dependencies:
    - A01: Valid homogeneity exponent
    - A04: Homogeneity
    - A05: Strict concavity
    - A06: Differentiability
    - AUX30: Gradient homogeneity
    - AUX35: Gradient injectivity
-/
theorem inferenceGradient_ray_correspondence
    {J : ℕ}
    (Ψ : InferenceTechnology J)
    (σ : ℝ)
    (hσ : ValidSigma σ)
    (hhom : HomogeneousInference Ψ σ)
    (hstrict : StrictlyConcaveTechnology Ψ)
    (hd : DifferentiableInference Ψ)
    (x y : AmbientTokens J)
    (hx : ∀ j, 0 < x j)
    (hy : ∀ j, 0 < y j)
    (c : ℝ)
    (hc : 0 < c)
    (hg :
      inferenceGradient Ψ x =
        c • inferenceGradient Ψ y) :
    x = (c ^ (σ - 1)⁻¹) • y := by

  let r : ℝ := c ^ (σ - 1)⁻¹

  have hr : 0 < r :=
    Real.rpow_pos_of_pos hc _

  have hrpow : r ^ (σ - 1) = c := by
    dsimp [r]
    exact Real.rpow_inv_rpow hc.le
      (ne_of_lt (sub_neg.mpr hσ.2))

  have hry : ∀ j, 0 < (r • y) j := by
    intro j
    change 0 < r * y j
    exact mul_pos hr (hy j)

  change x = r • y

  apply inferenceGradient_injective
    Ψ hstrict hd x (r • y) hx hry

  rw [inferenceGradient_homogeneous
    Ψ σ hhom hd r hr y hy, hrpow]

  exact hg

end

end BBS2026

-- Declaration verification

#check BBS2026.nonnegativeAmbient
#check BBS2026.nonnegativeAmbient_convex
#check BBS2026.ambientInference_strictConcaveOn
#check BBS2026.ambientInference_strict_support
#check BBS2026.tokenBasis_expansion
#check BBS2026.inferenceDifferential_eq_sum
#check BBS2026.inferenceGradient_injective
#check BBS2026.inferenceGradient_ray_correspondence

-- Axiomatic dependency audit

#print axioms BBS2026.nonnegativeAmbient_convex
#print axioms BBS2026.ambientInference_strictConcaveOn
#print axioms BBS2026.ambientInference_strict_support
#print axioms BBS2026.tokenBasis_expansion
#print axioms BBS2026.inferenceDifferential_eq_sum
#print axioms BBS2026.inferenceGradient_injective
#print axioms BBS2026.inferenceGradient_ray_correspondence
