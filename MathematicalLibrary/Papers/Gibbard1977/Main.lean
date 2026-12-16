module

public import MathematicalLibrary.Papers.Gibbard1977.Equation5
public import Mathlib.Tactic.FieldSimp

/-! Allan Gibbard, *Manipulation of Schemes that Mix Voting with Chance*
(Econometrica, 1977), Theorem on p. 671, proof on p. 677.
The voters are Fin m with m positive. Strict reports are permutations.
The mixture index can be any finite type, and the weights are profile-independent. -/
@[expose] public section
noncomputable section
open Finset FiniteLottery Function
namespace Gibbard1977
variable {m n : ℕ} {d : Mechanism m n}

def IsMixture (d : Mechanism m n) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (b : I → Mechanism m n),
    w ∈ simplex I ∧ (∀ j, 0 < w j) ∧ (∀ j, Decision (b j)) ∧
    (∀ j, AllVoters Localized (b j)) ∧ (∀ j, AllVoters Nonperverse (b j)) ∧
    (∀ j, Unilateral (b j) ∨ Duple (b j)) ∧ d = mix w b

abbrev Piece (m n : ℕ) := Option (Fin m) ⊕ Edge n

def piece (d : Mechanism m n) : Piece m n → Mechanism m n
  | .inl none => base d
  | .inl (some i) => unilateralPart d i
  | .inr e => edgePart (residual d) e

/-- Lemma 5, packaged as the data required for the final normalization. -/
theorem lemma5 (hm : 0 < m) (hd : Decision d) (h : Good d) :
    (∀ j, Good (piece d j)) ∧
    (∀ j, Unilateral (piece d j) ∨ Duple (piece d j)) ∧
    ∀ P z, d P z = ∑ j, piece d j P z := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|e)
    · rename_i o
      cases o with
      | none => exact base_good hd
      | some i => exact part_good h i
    · exact pair_good (residual_good h) e.property.ne
  · rintro (_|e)
    · rename_i o
      cases o with
      | none => exact .inl ⟨⟨0,hm⟩,fun _ _ _ => rfl⟩
      | some i => exact .inl (lemma4ii h.loc h.np i).2.2.1
    · exact .inr (pair_duple _ _ _)
  · intro P z
    rw [Fintype.sum_sum_type,Fintype.sum_option]
    exact equation5 h P z

private def scale (a : ℝ) (f : Mechanism m n) : Mechanism m n := fun P z => a⁻¹ * f P z

private theorem scale_good {a : ℝ} (ha : 0 < a) (h : Good d) : Good (scale a d) := by
  refine ⟨fun P z => mul_nonneg (inv_pos.mpr ha).le (h.pos P z),?_,?_⟩
  · intro P i A B Z hA hB
    unfold slice scale
    rw [← mul_sum,← mul_sum]
    exact congrArg (a⁻¹ * ·) (h.loc P i A B Z hA hB)
  · intro P i A B x y sw
    exact mul_le_mul_of_nonneg_left (h.np P i A B x y sw) (inv_pos.mpr ha).le

private theorem scale_kind (a : ℝ) (h : Unilateral d ∨ Duple d) :
    Unilateral (scale a d) ∨ Duple (scale a d) := by
  rcases h with ⟨i,hi⟩ | ⟨x,y,hxy⟩
  · exact .inl ⟨i,fun P Q he => by funext z; simp only [scale,hi P Q he]⟩
  · exact .inr ⟨x,y,fun P z hx hy => by rw [scale,hxy P z hx hy,mul_zero]⟩

private theorem drop_zero {I : Type} [Fintype I] (w f : I → ℝ)
    (h : ∀ i, ¬ 0 < w i → f i = 0) :
    ∑ i : {i // 0 < w i}, f i.val = ∑ i, f i := by
  rw [← sum_subtype (univ.filter fun i => 0 < w i)
    (p := fun i => 0 < w i) (by simp) f]
  exact sum_subset (filter_subset _ _) fun i hi hn => h i fun hp => hn (mem_filter.mpr ⟨hi,hp⟩)

/-- Delete weight-zero schemes, then divide each remaining scheme by its own weight. -/
private theorem normalize {I : Type} [Fintype I] (b : I → Mechanism m n) (hd : Decision d)
    (hg : ∀ i, Good (b i)) (hu : ∀ i, Unilateral (b i) ∨ Duple (b i))
    (he : ∀ P z, d P z = ∑ i, b i P z) : IsMixture d := by
  let P₀ : Reports m n := fun _ => Equiv.refl _
  let w (i : I) := ∑ z, b i P₀ z
  have hw (i) : 0 ≤ w i := sum_nonneg fun z _ => (hg i).pos P₀ z
  have weight (P) (i) : ∑ z, b i P z = w i := scheme_of_localized (hg i).loc P P₀
  have hz (P z i) (h : ¬0 < w i) : b i P z = 0 := by
    have ht := (weight P i).trans (le_antisymm (le_of_not_gt h) (hw i))
    exact (sum_eq_zero_iff_of_nonneg (fun a _ => (hg i).pos P a)).mp ht z (mem_univ z)
  let J := {i // 0 < w i}
  let c (j : J) := scale (w j.val) (b j.val)
  have hc (j : J) : Good (c j) := scale_good j.property (hg j.val)
  refine ⟨J,inferInstance,fun j => w j.val,c,⟨fun j => hw j.val,?_⟩,fun j => j.property,
    ?_,fun j => (hc j).loc,fun j => (hc j).np,fun j => scale_kind _ (hu j.val),?_⟩
  · rw [drop_zero w w (fun i h => le_antisymm (le_of_not_gt h) (hw i))]
    unfold w
    rw [sum_comm]
    simp_rw [← he]
    exact (hd P₀).2
  · intro j P
    refine ⟨(hc j).pos P,?_⟩
    unfold c scale
    rw [← mul_sum,weight,inv_mul_cancel₀ j.property.ne']
  · funext P z
    rw [he,mix,← drop_zero w (fun i => b i P z) (hz P z)]
    apply sum_congr rfl
    intro j _
    exact (mul_inv_cancel_left₀ j.property.ne' _).symm

/-- Strong theorem, including the locality and nonperversity of each component. -/
theorem theorem1977 (hm : 0 < m) (hd : Decision d) :
    Truthful d ↔ IsMixture d := by
  constructor
  · intro ht
    obtain ⟨hl,hn⟩ := (lemma2_profiles hd).mp ht
    obtain ⟨hg,hu,he⟩ := lemma5 hm hd ⟨fun P => (hd P).1,hl,hn⟩
    exact normalize (piece d) hd hg hu he
  · rintro ⟨I,fi,w,b,hw,_,hb,hl,hn,_,rfl⟩
    exact truthful_mixture b w hw hb hl hn
end Gibbard1977
