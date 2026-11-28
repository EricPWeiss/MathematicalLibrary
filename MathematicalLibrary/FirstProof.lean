module

theorem implication_transitivity
    (P Q R : Prop)
    (h₁ : P → Q)
    (h₂ : Q → R) :
    P → R := by
  intro hP
  have hQ : Q := h₁ hP
  exact h₂ hQ

#print axioms implication_transitivity
