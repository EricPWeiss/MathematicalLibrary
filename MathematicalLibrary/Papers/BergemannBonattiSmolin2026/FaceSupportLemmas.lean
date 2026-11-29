import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.BoundaryLemmas
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Module 13: Supporting prices on budget faces

Bergemann, Bonatti and Smolin (2026), Menu Pricing of Large Language Models.
Track PROP02: Appendix A, proof of Proposition 2, pp. 32–33.

Supplementary boundary justification: use a supergradient rather than
assuming that differentiability in the positive orthant extends to faces.
No extra differentiability or continuity of the technology is assumed.
-/

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace BBS2026
noncomputable section

/-- Strictly positive ambient vectors. -/
def positiveAmbient (J : ℕ) : Set (AmbientTokens J) :=
  {v | ∀ j, 0 < v j}

theorem positiveAmbient_isOpen (J : ℕ) : IsOpen (positiveAmbient J) := by
  have heq : positiveAmbient J = ⋂ j : Fin J, {v : AmbientTokens J | 0 < v j} := by
    ext v
    simp [positiveAmbient]
  rw [heq]
  exact isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (continuous_apply j))

/-- AUX61: A concave function on the nonnegative orthant has a supporting
    linear functional at a positive point, if it is bounded below there
    by its value at zero. The lower bound is automatic under monotonicity.
    This is a hypograph-separation argument, not a differentiability assumption. -/
theorem exists_orthant_support {J : ℕ}
    (g : AmbientTokens J → ℝ)
    (hg : ConcaveOn ℝ (nonnegativeAmbient J) g)
    (hbelow : ∀ v ∈ nonnegativeAmbient J, g 0 ≤ g v)
    (R : AmbientTokens J) (hR : ∀ j, 0 < R j) :
    ∃ H : AmbientTokens J →L[ℝ] ℝ,
      ∀ v ∈ nonnegativeAmbient J, g v - g R ≤ H (v - R) := by
  let A : Set (AmbientTokens J × ℝ) :=
    {p | p.1 ∈ nonnegativeAmbient J ∧ p.2 < g p.1}
  have hA : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    change x.1 ∈ nonnegativeAmbient J ∧ x.2 < g x.1 at hx
    change y.1 ∈ nonnegativeAmbient J ∧ y.2 < g y.1 at hy
    change a • x.1 + b • y.1 ∈ nonnegativeAmbient J ∧
      a * x.2 + b * y.2 < g (a • x.1 + b • y.1)
    refine ⟨hg.1 hx.1 hy.1 ha hb hab, ?_⟩
    have hconc := hg.2 hx.1 hy.1 ha hb hab
    change a * g x.1 + b * g y.1 ≤ g (a • x.1 + b • y.1) at hconc
    rcases lt_or_eq_of_le ha with hap | haz
    · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 hap)
        (mul_le_mul_of_nonneg_left hy.2.le hb)).trans_le hconc
    · have hbp : 0 < b := by linarith
      exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2.le ha)
        (mul_lt_mul_of_pos_left hy.2 hbp)).trans_le hconc
  have hRmem : R ∈ positiveAmbient J := hR
  have hRn : R ∈ nonnegativeAmbient J := fun j => (hR j).le
  have hAint : (interior A).Nonempty := by
    let U : Set (AmbientTokens J × ℝ) := positiveAmbient J ×ˢ Iio (g 0)
    have hUopen : IsOpen U := (positiveAmbient_isOpen J).prod isOpen_Iio
    have hUsub : U ⊆ A := by
      intro p hp
      change p.1 ∈ positiveAmbient J ∧ p.2 < g 0 at hp
      have hv : p.1 ∈ nonnegativeAmbient J := fun j => (hp.1 j).le
      exact ⟨hv, hp.2.trans_le (hbelow p.1 hv)⟩
    have hpoint : (R, g 0 - 1) ∈ U := ⟨hRmem, by change g 0 - 1 < g 0; linarith⟩
    exact ⟨(R, g 0 - 1), interior_maximal hUsub hUopen hpoint⟩
  have hout : (R, g R) ∉ interior A := by
    intro hin
    have ha := interior_subset hin
    change R ∈ nonnegativeAmbient J ∧ g R < g R at ha
    exact (lt_irrefl _) ha.2
  obtain ⟨L, hL, hsep⟩ := geometric_hahn_banach_of_nonempty_interior_point hA hout hAint
  let C : AmbientTokens J →L[ℝ] ℝ :=
    L.comp (ContinuousLinearMap.inl ℝ (AmbientTokens J) ℝ)
  let c : ℝ := L (0, 1)
  have hsplit (v : AmbientTokens J) (t : ℝ) : L (v, t) = C v + t * c := by
    have heq : (v, t) = (v, (0 : ℝ)) + t • ((0 : AmbientTokens J), (1 : ℝ)) := by
      ext <;> simp
    calc
      L (v, t) = L ((v, (0 : ℝ)) + t • ((0 : AmbientTokens J), (1 : ℝ))) := congrArg L heq
      _ = C v + t * c := by rw [map_add, map_smul] <;> rfl
  have hc_nonneg : 0 ≤ c := by
    have h := hsep (R, g R - 1) ⟨hRn, by linarith⟩
    rw [hsplit, hsplit] at h
    nlinarith
  -- If the vertical coefficient vanishes, C has a local maximum at R.
  -- A linear functional has zero derivative at a local maximum only if it is zero.
  have hc : 0 < c := by
    by_contra hn
    have hc0 : c = 0 := le_antisymm (le_of_not_gt hn) hc_nonneg
    have hmax : IsLocalMax (fun v : AmbientTokens J => C v) R := by
      change ∀ᶠ v in 𝓝 R, C v ≤ C R
      filter_upwards [(positiveAmbient_isOpen J).mem_nhds hRmem] with v hv
      have hvn : v ∈ nonnegativeAmbient J := fun j => (hv j).le
      have h := hsep (v, g v - 1) ⟨hvn, by linarith⟩
      simpa only [hsplit, hc0, mul_zero, add_zero] using h
    have hC0 : C = 0 := hmax.hasFDerivAt_eq_zero C.hasFDerivAt
    apply hL
    apply ContinuousLinearMap.ext
    intro p
    change L (p.1, p.2) = 0
    rw [hsplit, hC0, hc0]
    simp
  -- Extend the separation inequality from the strict hypograph to its graph.
  have hgraph (v : AmbientTokens J) (hv : v ∈ nonnegativeAmbient J) :
      L (v, g v) ≤ L (R, g R) := by
    let B : Set ℝ := {t | L (v, t) ≤ L (R, g R)}
    have hcont : Continuous (fun t : ℝ => L (v, t)) :=
      L.continuous.comp (continuous_const.prodMk continuous_id)
    have hclosed : IsClosed B := isClosed_le hcont continuous_const
    have hsub : Iio (g v) ⊆ B := fun t ht => hsep (v, t) ⟨hv, ht⟩
    have hcl : closure (Iio (g v)) ⊆ B := closure_minimal hsub hclosed
    apply hcl
    rw [closure_Iio]
    change g v ≤ g v
    exact le_rfl
  refine ⟨-(c⁻¹ • C), ?_⟩
  intro v hv
  have h := hgraph v hv
  rw [hsplit, hsplit] at h
  change g v - g R ≤ -(c⁻¹ * C (v - R))
  rw [map_sub]
  have hh : g v - g R ≤ (C R - C v) / c := by
    apply (le_div_iff₀ hc).2
    nlinarith
  convert hh using 1 <;> ring

/-- Zero inactive coordinates, leaving active ambient coordinates unchanged. -/
def budgetMask {J : ℕ} (X : TokenVector J) (v : AmbientTokens J) : AmbientTokens J :=
  fun j => if X.val j = 0 then 0 else v j

/-- AUX62: Masking preserves nonnegative vectors and convex combinations. -/
theorem budgetMask_nonneg {J : ℕ} (X : TokenVector J) (v : AmbientTokens J)
    (hv : v ∈ nonnegativeAmbient J) : budgetMask X v ∈ nonnegativeAmbient J := by
  intro j
  by_cases hj : X.val j = 0
  · simp [budgetMask, hj]
  · simpa [budgetMask, hj] using hv j

theorem budgetMask_mix {J : ℕ} (X : TokenVector J) (a b : ℝ)
    (v u : AmbientTokens J) :
    budgetMask X (a • v + b • u) = a • budgetMask X v + b • budgetMask X u := by
  funext j
  change (if X.val j = 0 then 0 else a * v j + b * u j) =
    a * (if X.val j = 0 then 0 else v j) + b * (if X.val j = 0 then 0 else u j)
  split <;> simp_all

/-- AUX63: The masked technology is concave; strictness may be lost on
    inactive coordinates, and is not needed for separation. -/
theorem maskedInference_concave {J : ℕ} (Ψ : InferenceTechnology J)
    (hstrict : StrictlyConcaveTechnology Ψ) (X : TokenVector J) :
    ConcaveOn ℝ (nonnegativeAmbient J) (fun v => ambientInference Ψ (budgetMask X v)) := by
  refine ⟨nonnegativeAmbient_convex J, ?_⟩
  intro v hv u hu a b ha hb hab
  change a • ambientInference Ψ (budgetMask X v) + b • ambientInference Ψ (budgetMask X u) ≤
    ambientInference Ψ (budgetMask X (a • v + b • u))
  rw [budgetMask_mix]
  exact (ambientInference_strictConcaveOn Ψ hstrict).concaveOn.2
    (budgetMask_nonneg X v hv) (budgetMask_nonneg X u hu) ha hb hab

/-- Pad zero budget coordinates with one, solely in the ambient space. -/
def paddedBudget {J : ℕ} (X : TokenVector J) : AmbientTokens J :=
  fun j => if X.val j = 0 then 1 else X.val j

theorem paddedBudget_pos {J : ℕ} (X : TokenVector J) (j : Fin J) :
    0 < paddedBudget X j := by
  by_cases hj : X.val j = 0
  · simp [paddedBudget, hj]
  · simpa [paddedBudget, hj] using lt_of_le_of_ne (X.property j) (Ne.symm hj)

/-- AUX64: Existence of a nonnegative supporting price vector on the active
    budget face. Inactive coordinates never contribute to feasible input
    differences. No face smoothness is asserted or assumed. -/
theorem exists_budgetFace_support {J : ℕ}
    (Ψ : InferenceTechnology J) (hmono : MonotoneTechnology Ψ)
    (hstrict : StrictlyConcaveTechnology Ψ) (X : TokenVector J) :
    ∃ g : AmbientTokens J, (∀ j, 0 ≤ g j) ∧
      ∀ y : TokenVector J, OnBudgetFace X y →
        Ψ y - Ψ X ≤ ∑ j : Fin J, (y.val j - X.val j) * g j := by
  classical
  let f : AmbientTokens J → ℝ := fun v => ambientInference Ψ (budgetMask X v)
  let R := paddedBudget X
  have hfmono (v u : AmbientTokens J) (hvu : ∀ j, v j ≤ u j) : f v ≤ f u := by
    apply hmono
    intro j
    change max (budgetMask X v j) 0 ≤ max (budgetMask X u j) 0
    apply max_le_max _ le_rfl
    by_cases hj : X.val j = 0
    · simp [budgetMask, hj]
    · simpa [budgetMask, hj] using hvu j
  obtain ⟨H, hH⟩ := exists_orthant_support f (maskedInference_concave Ψ hstrict X)
    (fun v hv => hfmono 0 v (fun j => hv j)) R (paddedBudget_pos X)
  let g : AmbientTokens J := fun j => H (tokenBasis j)
  have hsum (v : AmbientTokens J) : H v = ∑ j : Fin J, v j * g j := by
    calc
      H v = H (∑ j : Fin J, v j • tokenBasis j) := by rw [tokenBasis_expansion]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [map_smul] <;> rfl
  refine ⟨g, ?_, ?_⟩
  · intro j
    have hb (k : Fin J) : 0 ≤ tokenBasis j k := by
      unfold tokenBasis
      split <;> norm_num
    have hRplus : R + tokenBasis j ∈ nonnegativeAmbient J := by
      intro k
      exact add_nonneg (paddedBudget_pos X k).le (hb k)
    have hm := hfmono R (R + tokenBasis j) (fun k => le_add_of_nonneg_right (hb k))
    have hs := hH (R + tokenBasis j) hRplus
    have hdiff : R + tokenBasis j - R = tokenBasis j := by
      funext k
      change R k + tokenBasis j k - R k = tokenBasis j k
      ring
    rw [hdiff] at hs
    exact le_trans (sub_nonneg.mpr hm) hs
  · intro y hy
    let v : AmbientTokens J := fun j => if X.val j = 0 then 1 else y.val j
    have hv : v ∈ nonnegativeAmbient J := by
      intro j
      by_cases hj : X.val j = 0
      · simp [v, hj]
      · simpa [v, hj] using y.property j
    have hmaskR : budgetMask X R = X.val := by
      funext j
      by_cases hj : X.val j = 0 <;> simp [budgetMask, R, paddedBudget, hj]
    have hmaskv : budgetMask X v = y.val := by
      funext j
      by_cases hj : X.val j = 0
      · simp [budgetMask, v, hj, hy j hj]
      · simp [budgetMask, v, hj]
    have hdiff : v - R = y.val - X.val := by
      funext j
      change v j - R j = y.val j - X.val j
      by_cases hj : X.val j = 0
      · simp [v, R, paddedBudget, hj, hy j hj]
      · simp [v, R, paddedBudget, hj]
    have hs := hH v hv
    change ambientInference Ψ (budgetMask X v) - ambientInference Ψ (budgetMask X R) ≤ H (v - R) at hs
    rw [hmaskv, hmaskR, ambientInference_eq_token, ambientInference_eq_token, hdiff, hsum] at hs
    exact hs

end
end BBS2026

#print axioms BBS2026.positiveAmbient_isOpen
#print axioms BBS2026.exists_orthant_support
#print axioms BBS2026.budgetMask_nonneg
#print axioms BBS2026.budgetMask_mix
#print axioms BBS2026.maskedInference_concave
#print axioms BBS2026.paddedBudget_pos
#print axioms BBS2026.exists_budgetFace_support
