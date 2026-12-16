module

public import MathematicalLibrary.Papers.BrandlBrandtSeedig2016.Rational

/-! Fractional ranking profiles, §§2–3, and Lemma 3. The index set may list the
rankings with repetitions. Restriction retains their weights, so identical
restricted rankings contribute additively to each pairwise margin. -/
@[expose] public section
noncomputable section
namespace BBS2016
variable {I X C B : Type} [Fintype I]

/-- Positions start at the top. For strict rankings each row is injective.
The linear identities below do not need injectivity. -/
def margin (w : I → ℚ) (r : I → X → ℕ) (a b : X) : ℚ :=
  ∑ i, w i * ((if r i a < r i b then 1 else 0) - (if r i b < r i a then 1 else 0))

theorem margin_skew (w : I → ℚ) (r : I → X → ℕ) : Skew (margin w r) := by
  intro a b
  rw [margin, margin, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem profile_population [Fintype X] (r : I → X → ℕ) (w w' : I → ℚ)
    (p : X → ℚ) (hp : p ∈ ML (margin w r)) (hp' : p ∈ ML (margin w' r))
    (a : ℚ) (ha : a ∈ Set.Icc 0 1) :
    p ∈ ML (margin (a • w + (1-a) • w') r) := by
  have he : margin (a • w + (1-a) • w') r = a • margin w r + (1-a) • margin w' r := by
    funext x y
    simp only [margin, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  exact population _ _ p hp hp' a ha

/-- Every positive-weight voter ranks all of B on the same side of each outsider. -/
def Component (w : I → ℚ) (r : I → C ⊕ B → ℕ) : Prop :=
  ∀ i, w i ≠ 0 → ∀ c, ∀ b b',
    (r i (.inl c) < r i (.inr b) ↔ r i (.inl c) < r i (.inr b')) ∧
    (r i (.inr b) < r i (.inl c) ↔ r i (.inr b') < r i (.inl c))

def outer (r : I → C ⊕ B → ℕ) (b : B) (i : I) : Option C → ℕ
  | none => r i (.inr b)
  | some c => r i (.inl c)

def inner (r : I → C ⊕ B → ℕ) (i : I) (b : B) := r i (.inr b)

theorem profile_block (w : I → ℚ) (r : I → C ⊕ B → ℕ) (b : B) (h : Component w r) :
    margin w r = block (margin w (outer r b)) (margin w (inner r)) := by
  funext x y
  cases x <;> cases y
  · rfl
  · rename_i c j
    simp only [block, margin, outer]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    · obtain ⟨h₁,h₂⟩ := h i hi c j b
      exact congrArg (w i * ·) (congrArg₂ (· - ·) (if_congr h₁ rfl rfl) (if_congr h₂ rfl rfl))
  · rename_i j c
    simp only [block, margin, outer]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    · obtain ⟨h₁,h₂⟩ := h i hi c j b
      exact congrArg (w i * ·) (congrArg₂ (· - ·) (if_congr h₂ rfl rfl) (if_congr h₁ rfl rfl))
  · rfl

theorem profile_composition [Fintype B] [Fintype C] (w : I → ℚ)
    (r : I → C ⊕ B → ℕ) (b : B) (h : Component w r) (z : C ⊕ B → ℚ) :
    z ∈ ML (margin w r) ↔ ∃ p ∈ ML (margin w (outer r b)),
      ∃ u ∈ ML (margin w (inner r)), z = compose p u := by
  let _ : Nonempty B := ⟨b⟩
  rw [profile_block w r b h]
  exact rational_composition (margin_skew _ _) (margin_skew _ _) z
end BBS2016
