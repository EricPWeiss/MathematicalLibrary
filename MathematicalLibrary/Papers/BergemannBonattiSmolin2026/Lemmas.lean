
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.Assumptions

/-!
# Module 03: Auxiliary Lemmas

Bergemann, Bonatti and Smolin (2026).
Menu Pricing of Large Language Models.
arXiv:2502.07736v2.

This module establishes mathematical consequences
of the model's primitives and assumptions.

All required hypotheses are explicitly stated.
No additional economic assumptions are asserted.
-/

namespace BBS2026

noncomputable section

/-! ## Homogeneity -/

/-- BBS2026-AUX02:
    Homogeneity of inference technology implies
    homogeneity of gain in inference tokens.

    Dependencies:
    - EQ01: Multiplicative separability
    - A04: Homogeneity of inference technology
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
    strict concavity of gain in inference tokens,
    provided fine-tuning productivity is positive.

    Dependencies:
    - EQ01: Multiplicative separability
    - A05: Strict concavity of inference technology
    - Additional local hypothesis: Φ(z) > 0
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

end

end BBS2026

-- Verification of derived theorems

#check BBS2026.gain_homogeneous_inference
#check BBS2026.gain_strictConcave_inference

#print axioms BBS2026.gain_homogeneous_inference
#print axioms BBS2026.gain_strictConcave_inference
