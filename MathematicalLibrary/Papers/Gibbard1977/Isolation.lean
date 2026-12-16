module

public import MathematicalLibrary.Papers.Gibbard1977.Profiles

/-! Lemma 3, first assertion (Gibbard 1977, p. 673).
Switches of different pairs by different voters do not interact. -/
@[expose] public section
open Function
namespace Gibbard1977
variable {m n : ℕ} {d : Mechanism m n} {P Q : Reports m n} {i j : Fin m}
  {A B R S : Rank n} {x y w z : Fin n}

def delta (d : Mechanism m n) (P : Reports m n) (i : Fin m) (A B : Rank n) (y : Fin n) :=
  slice d P i B y - slice d P i A y

private theorem invariant_other (hl : AllVoters Localized d) (P : Reports m n)
    (hij : i ≠ j) (sj : Switch R S w z) (A : Rank n) (hy : y ≠ w ∧ y ≠ z) :
    slice d (update P j R) i A y = slice d (update P j S) i A y := by
  have h := responsive_of_localized (hl (update P i A) j) R S w z sj y hy.1 hy.2
  unfold slice at *
  rw [update_comm hij.symm,update_comm hij.symm]
  exact h

theorem two_switches (hl : AllVoters Localized d) (P : Reports m n)
    (hij : i ≠ j) (si : Switch A B x y) (sj : Switch R S w z)
    (hd : (y ≠ w ∧ y ≠ z) ∨ (x ≠ w ∧ x ≠ z)) :
    delta d (update P j R) i A B y = delta d (update P j S) i A B y := by
  unfold delta
  rcases hd with hy | hx
  · rw [invariant_other hl P hij sj B hy,invariant_other hl P hij sj A hy]
  · have h (T) := ((lemma1 _).2.mp (hl (update P j T) i)).2 A B x y si
    linarith [h R,h S,invariant_other hl P hij sj B hx,invariant_other hl P hij sj A hx]

/-- Voter i's own initial ranking A is fixed in the slice.
Only the other voters' comparisons between x and y matter for the switch effect. -/
theorem pairwise_isolated (hl : AllVoters Localized d) (si : Switch A B x y)
    (h : ∀ j, j ≠ i → (P j x < P j y ↔ Q j x < Q j y)) :
    delta d P i A B y = delta d Q i A B y := by
  apply replace_reports P Q (fun T => delta d P i A B y = delta d T i A B y) rfl
  intro T j ht ih
  refine ih.trans ?_
  by_cases he : j = i
  · simp [he,delta,slice,update_idem]
  have hf : T j x < T j y ↔ Q j x < Q j y := ht ▸ h j he
  have init : delta d T i A B y = delta d (update T j (T j)) i A B y := by
    rw [update_eq_self]
  apply switch_induction (P := T j) (Q := Q j)
    (fun L => delta d T i A B y = delta d (update T j L) i A B y) init
  intro R S w z sj h₁ h₂ hs
  refine hs.trans (two_switches hl T (Ne.symm he) si sj ?_)
  by_contra! both
  have hn := si.ne
  have hn' := sj.ne
  by_cases hy : y = w
  · have hx : x = z := both.2 (by exact fun e => hn (e.trans hy.symm))
    rw [← hy,← hx] at h₁ h₂
    exact lt_asymm h₁ (hf.mpr h₂)
  · have hy' := both.1 hy
    have hx : x = w := by
      by_contra hne
      exact hn ((both.2 hne).trans hy'.symm)
    rw [← hx,← hy'] at h₁ h₂
    exact lt_asymm (hf.mp h₁) h₂
end Gibbard1977
