module

public import MathematicalLibrary.Papers.Gibbard1977.Bottom

/-! Gibbard (1977), Lemma 3, pp. 673–674. Equations (1)–(3).
We use a fixed order for the outsiders in the final pair of positions. The proof
explicitly checks that alternative orders there give the same probability of y. -/
@[expose] public section
noncomputable section
namespace Gibbard1977
variable {m n : ℕ} {d : Mechanism m n} {P Q : Reports m n} {i : Fin m}
    {A B : Rank n} {x y : Fin n}

/-- Equation (2) is unchanged on any segment not crossing x and y, provided
the other voters agree across contexts on every outsider versus y. -/
theorem gap_invariant (hl : AllVoters Localized d)
    (h : ∀ j, j ≠ i → ∀ z, z ≠ x → z ≠ y → (P j z < P j y ↔ Q j z < Q j y))
    (ha : A x < A y ↔ B x < B y) :
    slice d P i A y - slice d Q i A y = slice d P i B y - slice d Q i B y := by
  apply switch_induction (P := A) (Q := B)
    (fun R => slice d P i A y - slice d Q i A y =
      slice d P i R y - slice d Q i R y) rfl
  intro R S w z sw hr hs ih
  refine ih.trans ?_
  by_cases hy : y = z
  · subst z
    have hw : w ≠ x := by
      rintro rfl
      exact lt_asymm (ha.mp hr) hs
    have he := pairwise_isolated hl sw (fun j hj => h j hj w hw sw.ne)
    unfold delta at he
    linarith
  by_cases hy' : y = w
  · subst w
    have hz : z ≠ x := by
      rintro rfl
      exact lt_asymm (ha.mpr hs) hr
    have he := pairwise_isolated hl sw.rev (fun j hj => h j hj z hz (Ne.symm hy))
    unfold delta at he
    linarith
  rw [responsive_of_localized (hl P i) R S w z sw y hy' hy,
    responsive_of_localized (hl Q i) R S w z sw y hy' hy]

/-- The five stages on p. 674. Stages (a),(b) precede the bottom switch (c).
Stages (d),(e) run the corresponding moves in reverse. -/
private theorem bottom_gap (hl : AllVoters Localized d) (sw : Switch A B x y)
    (h : ∀ j, j ≠ i → ∀ z, z ≠ x → z ≠ y → (P j z < P j y ↔ Q j z < Q j y))
    (L : Rank n) :
    delta d P i A B y - delta d Q i A B y =
      delta d P i (lastTwo L x y) (lastTwo L y x) y -
      delta d Q i (lastTwo L x y) (lastTwo L y x) y := by
  let g := fun R => slice d P i R y - slice d Q i R y
  -- (a) Put y last, keeping x above y.
  have a : g A = g (bottom A y) :=
    gap_invariant hl h (iff_of_true sw.before (bottom_last A sw.ne))
  -- (b) Move x just above y. The set above y is unchanged.
  have b : g (bottom A y) = g (lastTwo L x y) := by
    have habove (z) : bottom A y z < bottom A y y ↔ lastTwo L x y z < lastTwo L x y y := by
      by_cases hz : z = y
      · simp [hz]
      exact iff_of_true (bottom_last _ hz) (bottom_last _ hz)
    exact congrArg₂ (· - ·) (same_above (hl P i) y habove) (same_above (hl Q i) y habove)
  -- (d) Compare y in the penultimate position to y with x removed to last place.
  have e₁ : ¬ lastTwo L y x x < lastTwo L y x y := (bottom_last _ sw.ne.symm).not_gt
  have e₂ : ¬ bottom B x x < bottom B x y := (bottom_last _ sw.ne.symm).not_gt
  have c : g (lastTwo L y x) = g (bottom B x) :=
    gap_invariant hl h (iff_of_false e₁ e₂)
  -- (e) Restore x below y.
  have e : g (bottom B x) = g B := by
    have habove (z) : bottom B x z < bottom B x y ↔ B z < B y := by
      by_cases hz : z = x
      · subst z; exact iff_of_false e₂ sw.after.not_gt
      exact bottom_other B hz sw.ne.symm
    exact congrArg₂ (· - ·) (same_above (hl P i) y habove) (same_above (hl Q i) y habove)
  have h₁ := a.trans b
  have h₂ := c.trans e
  unfold g at h₁ h₂
  unfold delta
  linarith

def comparisons (P : Reports m n) (x y : Fin n) (j : Fin m) : Prop := P j x < P j y

open scoped Classical in
def placeLast (L : Rank n) (x y : Fin n) (u : Fin m → Prop) : Reports m n :=
  fun j => if u j then lastTwo L x y else lastTwo L y x

private theorem placeLast_order (h : x ≠ y) (L : Rank n) (P : Reports m n) (j : Fin m) :
    P j x < P j y ↔ placeLast L x y (comparisons P x y) j x <
      placeLast L x y (comparisons P x y) j y := by
  unfold placeLast comparisons
  split
  · exact iff_of_true (by assumption) (lastTwo_switch L h).before
  · exact iff_of_false (by assumption) (lastTwo_switch L h).after.not_gt

def swapped (A : Rank n) (x y : Fin n) := (Equiv.swap x y).trans A

theorem Switch.eq_swap (sw : Switch A B x y) : swapped A x y = B := by
  apply Equiv.Perm.ext
  intro z
  by_cases hx : z = x
  · simp [hx,swapped,sw.down]
  by_cases hy : z = y
  · simp [hy,swapped,sw.up]
  simp [sw.same z hx hy,swapped,Equiv.swap_apply_def,hx,hy]

/-- Lemma 3, second assertion. The baseline depends only on the vector of
pair comparisons. The residual depends only on the switching voter's order. -/
theorem decomposable (hl : AllVoters Localized d) (i : Fin m) (x y : Fin n) (hne : x ≠ y) :
    ∃ (γ : (Fin m → Prop) → ℝ) (δ : Rank n → ℝ),
      ∀ (P : Reports m n) A B, Switch A B x y →
      delta d P i A B y = γ (comparisons P x y) + δ A := by
  let L : Rank n := Equiv.refl _
  let P₀ : Reports m n := fun _ => L
  let T := lastTwo L x y
  let T' := lastTwo L y x
  let F := placeLast L x y (m := m)
  let γ := fun u => delta d (F u) i T T' y
  refine ⟨γ,fun R => delta d P₀ i R (swapped R x y) y - γ (comparisons P₀ x y),?_⟩
  intro P R S sw
  dsimp only
  rw [sw.eq_swap]
  let U := F (comparisons P x y)
  let V := F (comparisons P₀ x y)
  have h₁ : delta d P i R S y = delta d U i R S y :=
    pairwise_isolated hl sw fun j _ => placeLast_order hne L P j
  have h₂ : delta d P₀ i R S y = delta d V i R S y :=
    pairwise_isolated hl sw fun j _ => placeLast_order hne L P₀ j
  have ho (u : Fin m → Prop) (j : Fin m) (z : Fin n) (hx : z ≠ x) (hy : z ≠ y) :
      F u j z < F u j y := by
    unfold F placeLast
    split
    · exact (lastTwo_out L hx hy).1
    · exact (lastTwo_out L hx hy).2
  have h₃ : delta d U i R S y - delta d V i R S y =
      γ (comparisons P x y) - γ (comparisons P₀ x y) :=
    bottom_gap hl sw (fun j _ z hx hy => iff_of_true (ho _ j z hx hy) (ho _ j z hx hy)) L
  linarith
end Gibbard1977
