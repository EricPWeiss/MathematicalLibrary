module

import Mathlib.Data.Real.Basic

theorem addition_commutes (a b : ℝ) :
    a + b = b + a := by
  exact add_comm a b

#print axioms addition_commutes
