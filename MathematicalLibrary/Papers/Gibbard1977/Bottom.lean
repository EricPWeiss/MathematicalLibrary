module

public import MathematicalLibrary.Papers.Gibbard1977.Isolation

/-! Gibbard (1977), Definition 8, and details of moving a pair to the bottom. -/
@[expose] public section
noncomputable section
open Finset Function
namespace Gibbard1977
variable {n : ℕ} {x y : Fin n} {P Q : Rank n}

/-- Remove x from its position and append it at the bottom. -/
def pos (P : Rank n) (x a : Fin n) : Fin n :=
  ⟨if a = x then n - 1 else if P a < P x then (P a).val else (P a).val - 1, by
    split_ifs <;> omega⟩

theorem pos_inj (P : Rank n) (x : Fin n) : Injective (pos P x) := by
  intro a b hab
  by_contra hn
  have h := P.injective.ne hn
  have he := congrArg Fin.val hab
  simp only [pos] at he
  by_cases ha : a = x
  · subst a
    simp only [ite_true, ite_eq_right (Ne.symm hn)] at he
    split_ifs at he <;> omega
  by_cases hb : b = x
  · subst b
    simp only [ite_true, ite_eq_right ha] at he
    split_ifs at he <;> omega
  have h₁ := P.injective.ne ha
  have h₂ := P.injective.ne hb
  simp only [ite_eq_right ha, ite_eq_right hb] at he
  split_ifs at he <;> omega

def bottom (P : Rank n) (x : Fin n) : Rank n :=
  Equiv.ofBijective (pos P x) (Finite.injective_iff_bijective.mp (pos_inj P x))

theorem bottom_val (P : Rank n) (x a : Fin n) :
    (bottom P x a).val =
    if a = x then n - 1 else if P a < P x then (P a).val else (P a).val - 1 := rfl

theorem bottom_last (P : Rank n) {a x : Fin n} (ha : a ≠ x) :
    bottom P x a < bottom P x x := by
  have h := (bottom P x).injective.ne ha
  have he : (bottom P x x).val = n - 1 := by simp [bottom_val]
  omega

theorem bottom_other (P : Rank n) {a b x : Fin n} (ha : a ≠ x) (hb : b ≠ x) :
    bottom P x a < bottom P x b ↔ P a < P b := by
  have h₁ := P.injective.ne ha
  have h₂ := P.injective.ne hb
  rw [Fin.lt_def,bottom_val,bottom_val,ite_eq_right ha,ite_eq_right hb]
  split_ifs <;> omega

def lastTwo (P : Rank n) (x y : Fin n) := bottom (bottom P x) y

theorem lastTwo_pos (P : Rank n) (h : x ≠ y) :
    (lastTwo P x y x).val = n - 2 ∧ (lastTwo P x y y).val = n - 1 := by
  have hy := bottom_last P (Ne.symm h)
  constructor
  · rw [lastTwo,bottom_val,ite_eq_right h,ite_eq_right hy.not_gt,bottom_val,ite_eq_left rfl]
    omega
  · rw [lastTwo,bottom_val,ite_eq_left rfl]

theorem lastTwo_out (P : Rank n) {a : Fin n} (ha : a ≠ x) (hb : a ≠ y) :
    lastTwo P x y a < lastTwo P x y y ∧ lastTwo P y x a < lastTwo P y x y := by
  refine ⟨bottom_last _ hb,?_⟩
  by_cases h : y = x
  · subst y; exact bottom_last _ ha
  exact (bottom_other _ ha h).mpr (bottom_last _ hb)

theorem lastTwo_switch (P : Rank n) (h : x ≠ y) :
    Switch (lastTwo P x y) (lastTwo P y x) x y := by
  have h₁ := lastTwo_pos P h
  have h₂ := lastTwo_pos P (Ne.symm h)
  have hn := P.injective.ne h
  constructor
  · omega
  · exact Fin.ext (h₂.2.trans h₁.2.symm)
  · exact Fin.ext (h₂.1.trans h₁.1.symm)
  · intro z hx hy
    have hzx := P.injective.ne hx
    have hzy := P.injective.ne hy
    apply Fin.ext
    unfold lastTwo
    simp only [bottom_val, ite_eq_right hx, ite_eq_right hy, bottom_other P hy h,
      bottom_other P hx (Ne.symm h)]
    split_ifs <;> omega

/-- Localization implies that the probability of z depends only on the
alternatives above it, by subtracting the same two head sets as in Lemma 1. -/
theorem same_above {d : Slice n} (hl : Localized d) (z : Fin n)
    (h : ∀ a, P a < P z ↔ Q a < Q z) : d P z = d Q z := by
  apply switch_induction (P := P) (Q := Q) (fun R => d P z = d R z) rfl
  intro R S a b sw hp hq ih
  refine ih.trans (responsive_of_localized hl R S a b sw z ?_ ?_)
  · rintro rfl
    exact lt_asymm hp ((h b).mpr hq)
  · rintro rfl
    exact lt_asymm ((h a).mp hp) hq
end Gibbard1977
