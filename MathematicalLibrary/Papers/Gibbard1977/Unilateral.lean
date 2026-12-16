module

public import MathematicalLibrary.Papers.Gibbard1977.Decomposition

/-! Gibbard (1977), Definition 9 and Lemma 4, pp. 674–675. -/
@[expose] public section
noncomputable section
open Finset Function
namespace Gibbard1977
variable {m n : ℕ} {d : Mechanism m n} {i : Fin m} {A B : Rank n} {x y : Fin n}

theorem same_last {f : Slice n} (hl : Localized f) (P Q : Rank n) (z : Fin n) :
    f (bottom P z) z = f (bottom Q z) z := by
  apply same_above hl
  intro a
  by_cases h : a = z
  · simp [h]
  exact iff_of_true (bottom_last _ h) (bottom_last _ h)

theorem last_le {f : Slice n} (hl : Localized f) (hn : Nonperverse f) (P : Rank n)
    (z : Fin n) : f (bottom P z) z ≤ f P z := by
  apply switch_induction (P := bottom P z) (Q := P) (fun S => f (bottom P z) z ≤ f S z) le_rfl
  intro R S a b sw hab _ ih
  have hza : z ≠ a := by
    rintro rfl
    exact lt_asymm hab (bottom_last P sw.ne.symm)
  refine ih.trans ?_
  by_cases h : z = b
  · subst b; exact hn R S a z sw
  exact (responsive_of_localized hl R S a b sw z hza h).le

/-- Insert x into position t after first removing it. -/
private theorem insert_position (P : Rank n) (x t : Fin n) :
    ∃ R : Rank n, R x = t ∧ ∀ a, a ≠ x → (R a).val =
      if bottom P x a < t then (bottom P x a).val else (bottom P x a).val + 1 := by
  let b := bottom P x
  have hb (a : Fin n) (h : a ≠ x) : (b a).val + 1 < n := by
    have he : b a < b x := bottom_last P h
    omega
  let f : Fin n → Fin n := fun a =>
    ⟨if a = x then t.val else if b a < t then (b a).val else (b a).val + 1, by
      split
      · exact t.isLt
      · rename_i h; have := hb a h; split <;> omega⟩
  have hf : Injective f := by
    intro a c he
    by_contra h
    have hne := b.injective.ne h
    have ha := congrArg Fin.val he
    simp only [f] at ha
    split_ifs at ha <;> omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),?_,?_⟩
  · change f x = t
    apply Fin.ext
    simp [f]
  · intro a h
    change (f a).val = _
    simp [f,b,h]

/-- The report used to attain equation (4). Preserve all non-x comparisons,
putting x just above or below y according to the second report. -/
private theorem splice (h : x ≠ y) (P Q : Rank n) :
    ∃ R : Rank n, (R x < R y ↔ Q x < Q y) ∧
      ∀ z, z ≠ x → z ≠ y → (P z < P y ↔ R z < R y) := by
  let b := bottom P x
  have hy : b y < b x := bottom_last P h.symm
  let t : Fin n := ⟨if Q x < Q y then (b y).val else (b y).val + 1, by split <;> omega⟩
  obtain ⟨R,hr,hs⟩ := insert_position P x t
  have h₁ := hs y h.symm
  change (R y).val = if b y < t then (b y).val else (b y).val + 1 at h₁
  refine ⟨R,?_,?_⟩
  · rw [hr]
    by_cases hq : Q x < Q y
    · have ht : t = b y := by apply Fin.ext; simp [t,hq]
      have hlt : ¬ b y < t := by omega
      rw [ite_eq_right hlt] at h₁
      exact iff_of_true (by omega) hq
    · have ht : t.val = (b y).val + 1 := by simp [t,hq]
      have hlt : b y < t := by omega
      rw [ite_eq_left hlt] at h₁
      exact iff_of_false (by omega) hq
  · intro z hz _
    rw [← bottom_other P hz h.symm]
    have h₂ := hs z hz
    unfold b at *
    split_ifs at h₁ h₂ <;> omega

def gain (d : Mechanism m n) (i : Fin m) (A : Rank n) (z : Fin n) (P : Reports m n) :=
  slice d P i A z - slice d P i (bottom A z) z

def part (d : Mechanism m n) (i : Fin m) (A : Rank n) (z : Fin n) :=
  univ.inf' univ_nonempty (gain d i A z)

def unilateralPart (d : Mechanism m n) (i : Fin m) : Mechanism m n :=
  fun P => part d i (P i)

theorem part_nonneg (hl : AllVoters Localized d) (hn : AllVoters Nonperverse d)
    (i : Fin m) (A : Rank n) (z : Fin n) : 0 ≤ part d i A z :=
  le_inf' _ _ fun P _ => sub_nonneg.mpr (last_le (hl P i) (hn P i) A z)

/-- Lemma 4(i). The minimum of the first gain and the minimum switch
effect can be attained in one common context. -/
theorem lemma4i (hl : AllVoters Localized d) (i : Fin m) (sw : Switch A B x y) :
    part d i B y - part d i A y =
      univ.inf' univ_nonempty (fun P => delta d P i A B y) := by
  let e := fun P => delta d P i A B y
  have hadd (P) : gain d i B y P = gain d i A y P + e P := by
    unfold gain e delta
    rw [same_last (hl P i) B A y]
    ring
  apply le_antisymm
  · obtain ⟨P,_,hP⟩ := exists_mem_eq_inf' univ_nonempty (gain d i A y)
    obtain ⟨F,_,hF⟩ := exists_mem_eq_inf' univ_nonempty e
    choose Q hq hz using fun j => splice sw.ne (P j) (F j)
    have eq₁ : gain d i A y P = gain d i A y Q := by
      have h := gap_invariant (P := P) (Q := Q) (i := i) hl (fun j _ => hz j)
        (iff_of_true sw.before (bottom_last A sw.ne))
      unfold gain
      linarith
    have eq₂ : e Q = e F := pairwise_isolated hl sw (fun j _ => hq j)
    apply sub_le_iff_le_add.mpr
    refine (inf'_le (gain d i B y) (mem_univ Q)).trans ?_
    change gain d i B y Q ≤ univ.inf' univ_nonempty e + univ.inf' univ_nonempty (gain d i A y)
    rw [hadd,hP,hF,eq₁,eq₂,add_comm]
  · obtain ⟨Q,_,hQ⟩ := exists_mem_eq_inf' univ_nonempty (gain d i B y)
    apply le_sub_iff_add_le.mpr
    unfold part
    rw [hQ,hadd,add_comm]
    exact add_le_add (inf'_le _ (mem_univ Q)) (inf'_le _ (mem_univ Q))

theorem part_local (hl : AllVoters Localized d) (i : Fin m) : Localized (part d i) := by
  apply localized_of_pair
  · intro P Q x y sw z hx hy
    have he : gain d i P z = gain d i Q z := by
      funext R
      unfold gain
      rw [responsive_of_localized (hl R i) P Q x y sw z hx hy,same_last (hl R i) P Q z]
    unfold part
    rw [he]
  · intro P Q x y sw
    have he : (fun R => delta d R i P Q y) = (fun R => delta d R i Q P x) := by
      funext R
      unfold delta
      linarith [((lemma1 _).2.mp (hl R i)).2 P Q x y sw]
    have h := lemma4i hl i sw
    rw [he,← lemma4i hl i sw.rev] at h
    linarith

theorem part_nonperverse (hl : AllVoters Localized d) (hn : AllVoters Nonperverse d)
    (i : Fin m) : Nonperverse (part d i) := by
  intro P Q x y sw
  apply sub_nonneg.mp
  rw [lemma4i hl i sw]
  exact le_inf' _ _ fun R _ => sub_nonneg.mpr (hn R i P Q x y sw)

def Unilateral (f : Mechanism m n) : Prop := ∃ i, ∀ P Q, P i = Q i → f P = f Q

theorem lemma4ii (hl : AllVoters Localized d) (hn : AllVoters Nonperverse d)
    (i : Fin m) :
    (∀ P z, 0 ≤ unilateralPart d i P z) ∧ Scheme (unilateralPart d i) ∧
    Unilateral (unilateralPart d i) ∧ AllVoters Localized (unilateralPart d i) ∧
    AllVoters Nonperverse (unilateralPart d i) := by
  have hloc : AllVoters Localized (unilateralPart d i) := by
    intro P j R S Z hR hS
    by_cases he : i = j
    · subst j
      simpa only [slice,unilateralPart,update_self] using part_local hl i R S Z hR hS
    · simp [slice,unilateralPart,update_of_ne he]
  refine ⟨fun _ _ => part_nonneg hl hn i _ _,scheme_of_localized hloc,
    ⟨i,fun P Q h => by simp [unilateralPart,h]⟩,hloc,?_⟩
  intro P j R S x y sw
  by_cases he : i = j
  · subst j
    simpa only [slice,unilateralPart,update_self] using part_nonperverse hl hn i R S x y sw
  · simp [slice,unilateralPart,update_of_ne he]
end Gibbard1977
