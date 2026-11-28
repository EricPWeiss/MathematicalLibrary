
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Assumptions
import Mathlib.Tactic.NormNum

/-!
# Module 03: Auxiliary Lemmas

Bergemann, Bonatti and Smolin (2026).
Menu Pricing of Large Language Models.
arXiv:2502.07736v2.

All required hypotheses are explicitly stated.
No additional economic axioms are asserted.
-/

namespace BBS2026

noncomputable section

/-! ## Homogeneity -/

/-- BBS2026-AUX02:
    Homogeneity of inference technology implies
    homogeneity of gain in inference tokens.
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

/-! ## Concavity -/

/-- BBS2026-AUX03:
    Strict concavity of inference technology implies
    strict concavity of gain in inference tokens
    whenever fine-tuning productivity is positive.
-/
theorem gain_strictConcave_inference {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (hΨ : StrictlyConcaveTechnology Ψ)
    (z : TokenVector K)
    (hΦ : 0 < Φ z) :
    StrictlyConcaveTechnology
      (fun x => gain Ψ Φ x z) := by
  intro x y hxy a b ha hb hab
  calc
    a * gain Ψ Φ x z + b * gain Ψ Φ y z =
        (a * Ψ x + b * Ψ y) * Φ z := by
          simp only [gain, add_mul, mul_assoc]
    _ < Ψ (mixTokens a b
          (le_of_lt ha) (le_of_lt hb) x y) *
          Φ z :=
      mul_lt_mul_of_pos_right
        (hΨ x y hxy a b ha hb hab) hΦ
    _ = gain Ψ Φ
          (mixTokens a b
            (le_of_lt ha) (le_of_lt hb) x y) z := by
      rfl

/-! ## Boundary Properties -/

/-- Scaling the zero token vector leaves it unchanged. -/
theorem scaleTokens_zero {n : ℕ}
    (r : ℝ) (hr : 0 ≤ r) :
    scaleTokens r hr (zeroTokens n) =
      zeroTokens n := by
  apply Subtype.ext
  funext j
  simp only [scaleTokens, zeroTokens, mul_zero]

/-- BBS2026-AUX04:
    Positive-degree homogeneity implies Ψ(0) = 0.

    Dependencies:
    - A04: Homogeneity
    - Positive returns-to-scale parameter

    The upper bound σ < 1 is not required.
-/
theorem inference_zero_of_homogeneity {J : ℕ}
    (Ψ : InferenceTechnology J)
    (σ : ℝ)
    (hσ : 0 < σ)
    (h : HomogeneousInference Ψ σ) :
    Ψ (zeroTokens J) = 0 := by
  have htwo : (0 : ℝ) < 2 := by
    norm_num

  have heq := h 2 htwo (zeroTokens J)

  rw [scaleTokens_zero] at heq

  have hpow : 1 < Real.rpow 2 σ :=
    Real.one_lt_rpow (by norm_num) hσ

  have hfactor : Real.rpow 2 σ - 1 ≠ 0 :=
    ne_of_gt (sub_pos.mpr hpow)

  have hprod :
      (Real.rpow 2 σ - 1) *
        Ψ (zeroTokens J) = 0 := by
    rw [sub_mul, one_mul, ← heq, sub_self]

  exact (mul_eq_zero.mp hprod).resolve_left hfactor

/-- BBS2026-AUX05:
    Zero inference productivity implies zero gain
    for every fine-tuning allocation.

    Dependencies:
    - EQ01: Multiplicative separability
    - Zero inference productivity
-/
theorem gain_zero_inference {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (hΨ0 : Ψ (zeroTokens J) = 0)
    (z : TokenVector K) :
    gain Ψ Φ (zeroTokens J) z = 0 := by
  simp only [gain, hΨ0, zero_mul]

/-- BBS2026-AUX06:
    Gain cannot be strictly concave in fine-tuning
    tokens along the zero-inference boundary if
    at least two distinct fine-tuning vectors exist.
-/
theorem gain_not_strictConcave_at_zero {J K : ℕ}
    (Ψ : InferenceTechnology J)
    (Φ : FineTuningTechnology K)
    (hΨ0 : Ψ (zeroTokens J) = 0)
    (z₁ z₂ : TokenVector K)
    (hne : z₁ ≠ z₂) :
    ¬ StrictlyConcaveTechnology
      (fun z => gain Ψ Φ (zeroTokens J) z) := by
  intro hstrict

  have hhalf : (0 : ℝ) < 1 / 2 := by
    norm_num

  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by
    norm_num

  have hmid :=
    hstrict z₁ z₂ hne
      (1 / 2) (1 / 2)
      hhalf hhalf hsum

  have hzero (z : TokenVector K) :
      gain Ψ Φ (zeroTokens J) z = 0 :=
    gain_zero_inference Ψ Φ hΨ0 z

  have himpossible : (0 : ℝ) < 0 := by
    simpa only [hzero, mul_zero, add_zero] using hmid

  exact (lt_irrefl (0 : ℝ)) himpossible

end

end BBS2026

-- Verification

#check BBS2026.gain_homogeneous_inference
#check BBS2026.gain_strictConcave_inference
#check BBS2026.scaleTokens_zero
#check BBS2026.inference_zero_of_homogeneity
#check BBS2026.gain_zero_inference
#check BBS2026.gain_not_strictConcave_at_zero

#print axioms BBS2026.gain_homogeneous_inference
#print axioms BBS2026.gain_strictConcave_inference
#print axioms BBS2026.scaleTokens_zero
#print axioms BBS2026.inference_zero_of_homogeneity
#print axioms BBS2026.gain_zero_inference
#print axioms BBS2026.gain_not_strictConcave_at_zero
