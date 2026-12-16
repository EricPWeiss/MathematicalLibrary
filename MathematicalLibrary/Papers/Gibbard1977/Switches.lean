module

public import Mathlib.Data.Fintype.Perm
public import MathematicalLibrary.Papers.FiniteLottery

/-! Gibbard (1977), pp. 671–673. Strict rankings in position coordinates.
The path induction spells out the successive switches in the proofs of Lemmas 1 and 2. -/
@[expose] public section
open Finset
namespace Gibbard1977
abbrev Rank (n : ℕ) := Equiv.Perm (Fin n)
variable {n : ℕ} {P Q : Rank n} {x y : Fin n}

structure Switch (P Q : Rank n) (x y : Fin n) : Prop where
  adjacent : (P y).val = (P x).val + 1
  down : Q x = P y
  up : Q y = P x
  same : ∀ z, z ≠ x → z ≠ y → Q z = P z

theorem Switch.before (s : Switch P Q x y) : P x < P y :=
  Fin.lt_def.mpr (by have := s.adjacent; omega)

theorem Switch.ne (s : Switch P Q x y) : x ≠ y := fun h => s.before.ne (congrArg P h)

theorem Switch.after (s : Switch P Q x y) : Q y < Q x := by
  rw [s.up,s.down]
  exact s.before

theorem Switch.rev (s : Switch P Q x y) : Switch Q P y x where
  adjacent := by rw [s.down,s.up,s.adjacent]
  down := s.down.symm
  up := s.up.symm
  same z hz hz' := (s.same z hz' hz).symm

theorem Switch.other (s : Switch P Q x y) (z : Fin n) (hx : z ≠ x) (hy : z ≠ y)
    (a : Fin n) : P a < P z ↔ Q a < Q z := by
  have nx := P.injective.ne hx
  have ny := P.injective.ne hy
  have h := s.adjacent
  rw [s.same z hx hy]
  by_cases ha : a = x
  · rw [ha,s.down]; omega
  by_cases hb : a = y
  · rw [hb,s.up]; omega
  rw [s.same a ha hb]

theorem Switch.diff (s : Switch P Q x y) {a b : Fin n} (hab : P a < P b)
    (hba : Q b < Q a) : a = x ∧ b = y := by
  have ha : a = x ∨ a = y := by
    by_contra! h
    exact lt_asymm hab ((s.other a h.1 h.2 b).mpr hba)
  have hb : b = x ∨ b = y := by
    by_contra! h
    exact lt_asymm hba ((s.other b h.1 h.2 a).mp hab)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (lt_irrefl _ hab).elim
  · exact ⟨rfl,rfl⟩
  · exact (lt_asymm s.before hab).elim
  · exact (lt_irrefl _ hab).elim

def inversions (P Q : Rank n) :=
  (univ : Finset (Fin n × Fin n)).filter fun z => P z.1 < P z.2 ∧ Q z.2 < Q z.1

/-- Select the first misplaced alternative of the target order and move it one position up. -/
private theorem next_switch (hne : P ≠ Q) :
    ∃ R x y, Switch P R x y ∧ Q y < Q x := by
  let D := univ.filter fun i => P i ≠ Q i
  have hn : D.Nonempty := by
    by_contra he
    exact hne (Equiv.Perm.ext fun i => by
      by_contra hi
      exact he ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
  obtain ⟨y,hy,hmin⟩ := exists_min_image D Q hn
  have fixed (i) (hi : Q i < Q y) : P i = Q i := by
    by_contra hh
    exact hi.not_ge (hmin i (mem_filter.mpr ⟨mem_univ _,hh⟩))
  have lt : Q y < P y := by
    by_contra! he
    have h := he.lt_of_ne (mem_filter.mp hy).2
    let z := Q.symm (P y)
    have hz : Q z = P y := Q.apply_symm_apply _
    have hz' := P.injective ((fixed z (hz.trans_lt h)).trans hz)
    exact (mem_filter.mp hy).2 (by rw [← hz',fixed z (hz.trans_lt h)])
  let i : Fin n := ⟨(P y).val - 1, by omega⟩
  let x := P.symm i
  have he : P x = i := P.apply_symm_apply _
  have ha : (P y).val = (P x).val + 1 := by rw [he]; unfold i; simp; omega
  have hxy : x ≠ y := by intro h; rw [h] at ha; omega
  refine ⟨(Equiv.swap x y).trans P,x,y,⟨ha,by simp,by simp,?_⟩,?_⟩
  · intro z hx hy'
    simp [Equiv.swap_apply_def,hx,hy']
  · by_contra! hh
    have h := fixed x (hh.lt_of_ne (Q.injective.ne hxy))
    have hne' := Q.injective.ne hxy
    omega

/-- Every switch crosses a pair originally ordered x above y and finally y above x. -/
theorem switch_induction {P Q : Rank n} (property : Rank n → Prop) (start : property P)
    (step : ∀ R S x y, Switch R S x y → P x < P y → Q y < Q x →
      property R → property S) : property Q := by
  suffices aux : ∀ m : ℕ, ∀ R : Rank n, (inversions R Q).card = m →
      inversions R Q ⊆ inversions P Q → property R → property Q from
    aux _ P rfl (Subset.refl _) start
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro R hm hsub hR
    by_cases he : R = Q
    · exact he ▸ hR
    obtain ⟨S,x,y,hs,hq⟩ := next_switch he
    have hxy : (x,y) ∈ inversions R Q :=
      mem_filter.mpr ⟨mem_univ _,hs.before,hq⟩
    have hsm : inversions S Q ⊆ inversions R Q := by
      rintro ⟨a,b⟩ hab
      obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hab
      refine mem_filter.mpr ⟨mem_univ _,?_,h₂⟩
      change S a < S b at h₁
      change Q b < Q a at h₂
      change R a < R b
      by_contra! h
      have hne : b ≠ a := fun e => h₂.ne (congrArg Q e)
      obtain ⟨rfl,rfl⟩ := hs.rev.diff h₁ (h.lt_of_ne (R.injective.ne hne))
      exact lt_asymm hq h₂
    have hlt : inversions S Q ⊂ inversions R Q :=
      (ssubset_iff_of_subset hsm).mpr ⟨(x,y),hxy,fun h => lt_asymm hs.after (mem_filter.mp h).2.1⟩
    exact ih _ (hm ▸ card_lt_card hlt) S rfl (hsm.trans hsub)
      (step R S x y hs (mem_filter.mp (hsub hxy)).2.1 hq hR)
end Gibbard1977
