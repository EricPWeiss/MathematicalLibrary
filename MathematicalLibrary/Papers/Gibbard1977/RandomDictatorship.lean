module

public import MathematicalLibrary.Papers.Gibbard1977.Main

/-! Gibbard (1977), §5, Definitions 11–12 and Corollary 1 (Sonnenschein),
pp. 677–678. A positive component inherits every zero of a mixture.
Unanimity therefore rules out all duples and identifies each unilateral
component with the top choice of its controlling voter. -/
@[expose] public section
open Finset FiniteLottery
namespace Gibbard1977
variable {m n : ℕ} {d : Mechanism m n}

def Dictator (d : Mechanism m n) (i : Fin m) : Prop :=
  ∀ P x y, P i x < P i y → d P y = 0

def Dictatorial (d : Mechanism m n) : Prop := ∃ i, Dictator d i

def ExPost (d : Mechanism m n) : Prop :=
  ∀ P x y, (∀ i, P i x < P i y) → d P y = 0

def RandomDictatorship (d : Mechanism m n) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (b : I → Mechanism m n),
    w ∈ simplex I ∧ (∀ j, 0 < w j) ∧ (∀ j, Decision (b j)) ∧
    (∀ j, Dictatorial (b j)) ∧ d = mix w b

theorem exPost_component {I : Type} [Fintype I] {w : I → ℝ} {b : I → Mechanism m n}
    (hw : ∀ j, 0 < w j) (hb : ∀ j, Decision (b j))
    (he : ExPost (mix w b)) (j : I) : ExPost (b j) := by
  intro P x y h
  have hz := (sum_eq_zero_iff_of_nonneg (fun t _ => mul_nonneg (hw t).le ((hb t P).1 y))).mp
    (he P x y h) j (mem_univ _)
  exact (mul_eq_zero.mp hz).resolve_left (hw j).ne'

theorem no_duple (hn : 3 ≤ n) (hd : Decision d) (he : ExPost d) : ¬ Duple d := by
  rintro ⟨x,y,hxy⟩
  obtain ⟨z,hzx,hzy⟩ : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
    by_contra! h
    have hcard := card_le_card (show univ ⊆ ({x,y} : Finset (Fin n)) from
      fun z _ => by simp only [mem_insert, mem_singleton]; exact or_iff_not_imp_left.mpr (h z))
    rw [card_univ, Fintype.card_fin] at hcard
    have hle := card_insert_le x {y}
    rw [card_singleton] at hle
    omega
  let P : Reports m n := fun _ => Equiv.swap z ⟨0, by omega⟩
  have top (a) (h : z ≠ a) (i : Fin m) : P i z < P i a := by
    have hne := (P i).injective.ne h
    have hz : P i z = ⟨0, by omega⟩ := Equiv.swap_apply_left _ _
    have hv : (P i z).val = 0 := congrArg Fin.val hz
    omega
  have hz : ∑ a, d P a = 0 := by
    apply sum_eq_zero
    intro a _
    by_cases hx : a = x
    · exact hx.symm ▸ he P z x (top _ hzx)
    by_cases hy : a = y
    · exact hy.symm ▸ he P z y (top _ hzy)
    exact hxy P a hx hy
  exact one_ne_zero ((hd P).2.symm.trans hz)

theorem unilateral_dictatorial (hu : Unilateral d) (he : ExPost d) :
    Dictatorial d := by
  obtain ⟨i,hi⟩ := hu
  refine ⟨i,?_⟩
  intro P x y h
  rw [hi P (fun _ => P i) rfl]
  exact he _ x y (fun _ => h)

/-- Sonnenschein's random dictatorship corollary. -/
theorem corollary1 (hm : 0 < m) (hn : 3 ≤ n) (hd : Decision d)
    (ht : Truthful d) (he : ExPost d) : RandomDictatorship d := by
  obtain ⟨I,fi,w,b,hw,hpos,hb,_,_,hkind,rfl⟩ := (theorem1977 hm hd).mp ht
  refine ⟨I,fi,w,b,hw,hpos,hb,?_,rfl⟩
  intro j
  have hp := exPost_component hpos hb he j
  exact unilateral_dictatorial ((hkind j).resolve_right (no_duple hn (hb j) hp)) hp

end Gibbard1977
