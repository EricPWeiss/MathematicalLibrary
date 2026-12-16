module

public import MathematicalLibrary.Papers.Gibbard1977.Switches

/-! Gibbard (1977), Definitions 4–6 and Lemma 1, pp. 671–672.
Work in one voter's reports with every other report held fixed.
The identities hold even for signed weights. The profile version is in Profiles. -/
@[expose] public section
open Finset
namespace Gibbard1977
variable {n : ℕ}
abbrev Slice (n : ℕ) := Rank n → Fin n → ℝ

def Heads (P : Rank n) (Z : Finset (Fin n)) : Prop :=
  ∀ a b, P a < P b → b ∈ Z → a ∈ Z

def Localized (d : Slice n) : Prop :=
  ∀ P Q Z, Heads P Z → Heads Q Z → ∑ z ∈ Z, d P z = ∑ z ∈ Z, d Q z

def SameWeight (d : Slice n) : Prop := ∀ P Q, ∑ z, d P z = ∑ z, d Q z

def Responsive (d : Slice n) : Prop :=
  ∀ P Q x y, Switch P Q x y → ∀ z, z ≠ x → z ≠ y → d P z = d Q z

def PairMass (d : Slice n) : Prop :=
  ∀ P Q x y, Switch P Q x y → d P x + d P y = d Q x + d Q y

variable {d : Slice n}

theorem weight_of_localized (h : Localized d) : SameWeight d :=
  fun P Q => h P Q univ (fun a _ _ _ => mem_univ a) (fun a _ _ _ => mem_univ a)

/-- (i) implies (ii). Subtract the weights of W and W ∪ {z}. -/
theorem responsive_of_localized (h : Localized d) : Responsive d := by
  intro P Q x y sw z hx hy
  let W := fun S : Rank n => univ.filter fun a => S a < S z
  have hw (S) : Heads S (W S) := by
    intro a b hab hb
    exact mem_filter.mpr ⟨mem_univ _, hab.trans (mem_filter.mp hb).2⟩
  have hi (S) : Heads S (insert z (W S)) := by
    intro a b hab hb
    apply mem_insert_of_mem
    rcases mem_insert.mp hb with rfl | hb
    · exact mem_filter.mpr ⟨mem_univ _,hab⟩
    · exact hw S a b hab hb
  have he : W P = W Q := by
    ext a
    simpa only [W,mem_filter,mem_univ,true_and] using sw.other z hx hy a
  have h₁ := h P Q (W P) (hw P) (he.symm ▸ hw Q)
  have h₂ := h P Q (insert z (W P)) (hi P) (he.symm ▸ hi Q)
  have hz : z ∉ W P := by simp [W]
  rw [sum_insert hz, sum_insert hz,h₁] at h₂
  exact add_right_cancel h₂

/-- Split off a pair and retain the other terms for both switch arguments. -/
theorem separate {Z : Finset (Fin n)} {x y : Fin n} (hne : x ≠ y)
    (hx : x ∈ Z) (hy : y ∈ Z) (f : Fin n → ℝ) :
    ∑ i ∈ Z, f i = (∑ i ∈ Z \ {x,y}, f i) + (f x + f y) := by
  have hs : ({x,y} : Finset _) ⊆ Z := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy
  rw [← sum_pair hne, sum_sdiff hs]

private theorem outside (hr : Responsive d) {P Q : Rank n} {x y : Fin n}
    (sw : Switch P Q x y) (Z : Finset (Fin n)) :
    ∑ z ∈ Z \ {x,y}, d P z = ∑ z ∈ Z \ {x,y}, d Q z := by
  apply sum_congr rfl
  intro z hz
  have hz' := (mem_sdiff.mp hz).2
  simp only [mem_insert,mem_singleton,not_or] at hz'
  exact hr P Q x y sw z hz'.1 hz'.2

/-- (ii) implies (iii). Subtract unchanged outside weight from the total. -/
theorem pair_of_weight (hw : SameWeight d) (hr : Responsive d) : PairMass d := by
  intro P Q x y sw
  have h := hw P Q
  rw [separate sw.ne (mem_univ _) (mem_univ _) (d P),
    separate sw.ne (mem_univ _) (mem_univ _) (d Q), outside hr sw] at h
  exact add_left_cancel h

/-- (iii) implies (i). Every crossed pair lies wholly in Z or wholly outside it. -/
theorem localized_of_pair (hr : Responsive d) (hp : PairMass d) : Localized d := by
  intro P Q Z hP hQ
  apply switch_induction (P := P) (Q := Q)
    (fun R => ∑ z ∈ Z, d P z = ∑ z ∈ Z, d R z) rfl
  intro R S x y sw hxy hyx ih
  refine ih.trans ?_
  by_cases hx : x ∈ Z
  · have hy := hQ y x hyx hx
    rw [separate sw.ne hx hy (d R), separate sw.ne hx hy (d S), outside hr sw,
      hp R S x y sw]
  · have hy : y ∉ Z := fun h => hx (hP x y hxy h)
    exact sum_congr rfl fun z hz => hr R S x y sw z
      (fun he => hx (he ▸ hz)) (fun he => hy (he ▸ hz))

theorem lemma1 (d : Slice n) :
    (Localized d ↔ SameWeight d ∧ Responsive d) ∧
    (Localized d ↔ Responsive d ∧ PairMass d) := by
  constructor
  · exact ⟨fun h => ⟨weight_of_localized h,responsive_of_localized h⟩,
      fun ⟨w,r⟩ => localized_of_pair r (pair_of_weight w r)⟩
  · exact ⟨fun h => ⟨responsive_of_localized h,
      pair_of_weight (weight_of_localized h) (responsive_of_localized h)⟩,
      fun ⟨r,p⟩ => localized_of_pair r p⟩
end Gibbard1977
