module

public import MathematicalLibrary.Papers.BrandlBrandtSeedig2016.Composition
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Supporting argument for the rational domain in §2.
The authors invoke minimax in §5. The passage back from mathlib's real theorem
to rational lotteries is an additional Lean lemma, not a proof attributed to the paper.
Approximate the identity on a rational basis while preserving finitely many strict signs.
Linear equalities are preserved exactly. -/
@[expose] public section
noncomputable section
open Finset
namespace BBS2016
variable {K X : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype X]

theorem columns {M : Margin X K} (p : X → K) :
    p ∈ ML M ↔ p ∈ lot K X ∧ ∀ j, 0 ≤ ∑ i, p i * M i j := by
  classical
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun j => ?_⟩
    have hh := h (fun i => if i = j then 1 else 0)
      ⟨fun i => by dsimp only; split <;> simp, by simp⟩
    simpa [pay] using hh
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun q hq => ?_⟩
    unfold pay
    rw [sum_comm]
    exact sum_nonneg fun j _ => by rw [← sum_mul]; exact mul_nonneg (h j) (hq.1 j)

private theorem preserve (s : Finset ℝ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ x ∈ s, 0 ≤ x → 0 ≤ f x := by
  classical
  let ι := ↥(Module.Basis.ofVectorSpaceIndex ℚ ℝ)
  let b : Module.Basis ι ℚ ℝ := Module.Basis.ofVectorSpace ℚ ℝ
  let t := (insert 1 s).filter fun x => 0 < x
  let U := ⋂ x : ↥t, {w : ι → ℝ | 0 < b.constr ℚ w x.val}
  have hcont (x : ℝ) : Continuous (fun w : ι → ℝ => b.constr ℚ w x) := by
    simp only [Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have ho : IsOpen U := isOpen_iInter_of_finite fun x => isOpen_lt continuous_const (hcont x)
  have hu : U.Nonempty := by
    refine ⟨fun i => LinearMap.id (R := ℚ) (b i), Set.mem_iInter.mpr fun x => ?_⟩
    have he := b.constr_self ℚ (LinearMap.id : ℝ →ₗ[ℚ] ℝ)
    change 0 < b.constr ℚ (fun i => (LinearMap.id : ℝ →ₗ[ℚ] ℝ) (b i)) x.val
    rw [he, LinearMap.id_apply]
    exact (mem_filter.mp x.property).2
  have hd := DenseRange.piMap (ι := ι)
    (fun _ => (Rat.denseRange_cast : DenseRange (Rat.cast : ℚ → ℝ)))
  obtain ⟨w,hw⟩ := hd.exists_mem_open ho hu
  let g : ℝ →ₗ[ℚ] ℚ := b.constr ℚ w
  have hg (x : ℝ) (hx : x ∈ t) : 0 < g x := by
    have h := Set.mem_iInter.mp hw (⟨x,hx⟩ : ↥t)
    change 0 < b.constr ℚ (fun i => (w i : ℝ)) x at h
    apply (Rat.cast_pos (K := ℝ)).mp
    simpa [g, Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def, Rat.cast_sum] using h
  have hg1 := hg 1 (by simp [t])
  refine ⟨(g 1)⁻¹ • g, ?_, fun x hx hx' => ?_⟩
  · simp [hg1.ne']
  · rw [LinearMap.smul_apply, smul_eq_mul]
    apply mul_nonneg (inv_nonneg.mpr hg1.le)
    rcases hx'.eq_or_lt with he | he
    · simp [← he]
    · exact (hg x (by simp [t, hx, he])).le

/-- Rational minimax consequence on the paper's actual lottery domain. -/
theorem exists_rational_ML [Nonempty X] {M : Margin X ℚ} (h : Skew M) :
    (ML M).Nonempty := by
  classical
  let R : Margin X ℝ := fun i j => M i j
  have hs : Skew R := by
    intro i j
    simp only [R, h i j, Rat.cast_neg]
  obtain ⟨p,hp⟩ := exists_ML hs
  obtain ⟨⟨hp₀,hp₁⟩,hc⟩ := (columns p).mp hp
  let v := fun j => ∑ i, p i * R i j
  obtain ⟨f,h1,hf⟩ := preserve (univ.image p ∪ univ.image v)
  refine ⟨fun i => f (p i), (columns _).mpr ⟨⟨fun i => ?_, ?_⟩,fun j => ?_⟩⟩
  · exact hf _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))) (hp₀ i)
  · rw [← map_sum, hp₁, h1]
  · have hv := hf _ (mem_union_right _ (mem_image_of_mem v (mem_univ j))) (hc j)
    have he (i) : f (p i * R i j) = f (p i) * M i j := by
      rw [mul_comm, show R i j * p i = M i j • p i by rw [Rat.smul_def], map_smul]
      exact mul_comm _ _
    simpa only [v, map_sum, he] using hv

theorem rational_composition {C B : Type} [Fintype C] [Fintype B] [Nonempty B]
    {A : Margin (Option C) ℚ} {D : Margin B ℚ} (hA : Skew A) (hD : Skew D) (r : C ⊕ B → ℚ) :
    r ∈ ML (block A D) ↔ ∃ p ∈ ML A, ∃ u ∈ ML D, r = compose p u :=
  composition hA hD (exists_rational_ML hD) r
end BBS2016
