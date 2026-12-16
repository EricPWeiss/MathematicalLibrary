module

public import MathematicalLibrary.Papers.Gibbard1977.Residual

/-! Lemma 5, pp. 676–677. The two-alternative components.
The outsiders have a fixed order in packaged profiles. The invariance
lemma below verifies that this is equivalent to retaining their original order. -/
@[expose] public section
noncomputable section
open Function Finset
namespace Gibbard1977
variable {m n : ℕ} {c : Mechanism m n} {x y a b : Fin n} {A B : Rank n}

def Duple (d : Mechanism m n) : Prop :=
  ∃ x y, ∀ P z, z ≠ x → z ≠ y → d P z = 0

def pack (x y : Fin n) (P : Reports m n) :=
  placeLast (Equiv.refl _) x y (comparisons P x y)

def pair (c : Mechanism m n) (x y : Fin n) : Mechanism m n := fun P z =>
  if z = x ∨ z = y then c (pack x y P) z else 0

theorem pair_duple (c : Mechanism m n) (x y : Fin n) : Duple (pair c x y) :=
  ⟨x,y,fun P z hx hy => by simp [pair,hx,hy]⟩

theorem pack_flip (hne : x ≠ y) (P : Reports m n) : pack x y P = pack y x P := by
  funext j
  unfold pack placeLast comparisons
  have h := (P j).injective.ne hne
  split_ifs <;> first | rfl | omega

theorem pair_flip (c : Mechanism m n) (hne : x ≠ y) : pair c x y = pair c y x := by
  funext P z
  unfold pair
  rw [pack_flip hne P]
  exact if_congr or_comm rfl rfl

theorem all_same_above (hl : AllVoters Localized c) (P Q : Reports m n) (z : Fin n)
    (h : ∀ i w, P i w < P i z ↔ Q i w < Q i z) : c P z = c Q z := by
  apply replace_reports P Q (fun R => c P z = c R z) rfl
  intro R i hi ih
  refine ih.trans ?_
  have he := same_above (hl R i) z (h i)
  unfold slice at he
  rwa [← hi,update_eq_self] at he

/-- At either of the bottom two positions only the order of the pair matters. -/
theorem pair_invariant (hl : AllVoters Localized c) (hne : x ≠ y) (P : Reports m n)
    (L : Reports m n) :
    pair c x y P y = c (fun i => if P i x < P i y then lastTwo (L i) x y
      else lastTwo (L i) y x) y := by
  simp only [pair,or_true,↓reduceIte]
  apply all_same_above hl
  intro i z
  unfold pack placeLast comparisons
  by_cases hz : z = y
  · simp [hz]
  by_cases hx : z = x
  · subst z
    split
    · exact iff_of_true (lastTwo_switch _ hne).before (lastTwo_switch _ hne).before
    · exact iff_of_false (lastTwo_switch _ hne).after.not_gt (lastTwo_switch _ hne).after.not_gt
  split
  · exact iff_of_true (lastTwo_out _ hx hz).1 (lastTwo_out _ hx hz).1
  · exact iff_of_true (lastTwo_out _ hx hz).2 (lastTwo_out _ hx hz).2

/-- The actual pair switch becomes the bottom switch in the component. -/
private theorem packed_switch (P : Reports m n) (i : Fin m) (sw : Switch A B x y) :
    ∃ T U, Switch T U x y ∧
      pack x y (update P i A) = update (pack x y P) i T ∧
      pack x y (update P i B) = update (pack x y P) i U := by
  let L : Rank n := Equiv.refl _
  refine ⟨_,_,lastTwo_switch L sw.ne,?_,?_⟩
  · funext j
    by_cases hj : j = i
    · subst j
      simp [pack,placeLast,comparisons,sw.before,L]
    · by_cases h : P j x < P j y <;> simp [pack,placeLast,comparisons,update_of_ne hj,h]
  · funext j
    by_cases hj : j = i
    · subst j
      simp [pack,placeLast,comparisons,sw.after.not_gt,L]
    · by_cases h : P j x < P j y <;> simp [pack,placeLast,comparisons,update_of_ne hj,h]

theorem pair_delta (hi : Ignores c) (P : Reports m n) (i : Fin m) (sw : Switch A B x y) :
    delta (pair c x y) P i A B y = delta c P i A B y := by
  obtain ⟨T,U,st,h₁,h₂⟩ := packed_switch P i sw
  have hh := hi i x y (pack x y P) P T U A B st sw fun j _ =>
    (placeLast_order sw.ne _ P j).symm
  unfold delta slice pair
  rw [h₁,h₂]
  simpa [delta, slice] using hh

def Matched (x y a b : Fin n) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem pair_unchanged (c : Mechanism m n) (P : Reports m n) (i : Fin m)
    (sw : Switch A B x y) (hne : a ≠ b) (hd : ¬ Matched x y a b) :
    slice (pair c a b) P i A = slice (pair c a b) P i B := by
  have h : A a < A b ↔ B a < B b := by
    constructor
    · intro hab
      by_contra! hh
      obtain ⟨h₁,h₂⟩ := sw.diff hab (hh.lt_of_ne (B.injective.ne hne.symm))
      exact hd (.inl ⟨h₁.symm,h₂.symm⟩)
    · intro hab
      by_contra! hh
      obtain ⟨h₁,h₂⟩ := sw.rev.diff hab (hh.lt_of_ne (A.injective.ne hne.symm))
      exact hd (.inr ⟨h₂.symm,h₁.symm⟩)
  have he : comparisons (update P i A) a b = comparisons (update P i B) a b := by
    funext j
    by_cases hji : j = i
    · subst j; exact propext (by simpa only [comparisons,update_self] using h)
    · simp [comparisons,update_of_ne hji]
  funext z
  unfold slice pair pack
  rw [he]

private theorem own_pair (hc : Good c) (P : Reports m n) (i : Fin m) (sw : Switch A B x y) :
    (∀ z, z ≠ x → z ≠ y → slice (pair c x y) P i A z = slice (pair c x y) P i B z) ∧
    (slice (pair c x y) P i A x + slice (pair c x y) P i A y =
      slice (pair c x y) P i B x + slice (pair c x y) P i B y) ∧
    slice (pair c x y) P i A y ≤ slice (pair c x y) P i B y := by
  obtain ⟨T,U,st,h₁,h₂⟩ := packed_switch P i sw
  refine ⟨fun z hx hy => by simp [slice,pair,hx,hy],?_,?_⟩
  · simp only [slice,pair,h₁,h₂,or_true,true_or,↓reduceIte]
    exact ((lemma1 _).2.mp (hc.loc (pack x y P) i)).2 T U x y st
  · simp only [slice,pair,h₁,h₂,or_true,↓reduceIte]
    exact hc.np (pack x y P) i T U x y st

theorem pair_good (hc : Good c) (hab : a ≠ b) : Good (pair c a b) := by
  have h (P : Reports m n) (i : Fin m) (A B : Rank n) (x y : Fin n) (sw : Switch A B x y) :
      (∀ z, z ≠ x → z ≠ y → slice (pair c a b) P i A z = slice (pair c a b) P i B z) ∧
      (slice (pair c a b) P i A x + slice (pair c a b) P i A y =
        slice (pair c a b) P i B x + slice (pair c a b) P i B y) ∧
      slice (pair c a b) P i A y ≤ slice (pair c a b) P i B y := by
    by_cases hm : Matched x y a b
    · rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact own_pair hc P i sw
      · rw [pair_flip c hab]
        exact own_pair hc P i sw
    · rw [pair_unchanged c P i sw hab hm]
      exact ⟨fun _ _ _ => rfl,rfl,le_rfl⟩
  refine ⟨fun P z => ?_,fun P i => ?_,fun P i A B x y sw => (h P i A B x y sw).2.2⟩
  · unfold pair
    split
    · exact hc.pos _ _
    · exact le_rfl
  · exact localized_of_pair (fun A B x y sw => (h P i A B x y sw).1)
      (fun A B x y sw => (h P i A B x y sw).2.1)
end Gibbard1977
