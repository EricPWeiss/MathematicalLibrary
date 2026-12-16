module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Tactic.Linarith

/-! Finite probability simplex in coordinates, shared by the paper formalizations. -/
@[expose] public section
noncomputable section
namespace FiniteLottery
open Finset Set
variable {X : Type} [Fintype X]

def simplex (X : Type) [Fintype X] : Set (X → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

theorem compact (X : Type) [Fintype X] : IsCompact (simplex X) := by
  have he : simplex X = Icc (0 : X → ℝ) 1 ∩ {p | ∑ i, p i = 1} := by
    ext p
    constructor
    · rintro ⟨hp, hs⟩
      refine ⟨⟨hp, fun i => ?_⟩,hs⟩
      exact (single_le_sum (fun a _ => hp a) (mem_univ i)).trans hs.le
    · exact fun h => ⟨h.1.1, h.2⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem convex (X : Type) [Fintype X] : Convex ℝ (simplex X) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hp.2, hq.2, mul_one, hab]

open scoped Classical in
def point (a : X) (b : X) : ℝ := if b = a then 1 else 0

theorem point_mem (a : X) : point a ∈ simplex X := by
  classical
  refine ⟨fun i => ?_, ?_⟩
  · unfold point
    split <;> norm_num
  · rw [sum_eq_single a]
    · simp [point]
    · exact fun b _ hb => by simp [point,hb]
    · simp

theorem nonempty (X : Type) [Fintype X] [Nonempty X] : (simplex X).Nonempty :=
  ⟨_, point_mem (Classical.arbitrary X)⟩
end FiniteLottery
