module

public import MathematicalLibrary.Papers.FiniteLottery
public import Mathlib.Topology.Sion
public import Mathlib.Tactic.Ring

/-! Brandl, Brandt & Seedig (2016), §5, pp. 10–11 in the authors' PDF.
Use the majority margins themselves. The payoff is the bilinear extension pᵀ M q.
The minimax invocation uses mathlib's real saddle-point form. -/
@[expose] public section
noncomputable section
open Finset FiniteLottery
namespace BBS2016

abbrev Margin (X K : Type) := X → X → K
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def lot (K X : Type) [Field K] [LinearOrder K] [Fintype X] : Set (X → K) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

variable {X : Type} [Fintype X] {M : Margin X K}

def Skew (M : Margin X K) : Prop := ∀ a b, M a b = - M b a

def pay (M : Margin X K) (p q : X → K) : K := ∑ i, ∑ j, p i * M i j * q j

def ML (M : Margin X K) : Set (X → K) :=
  {p | p ∈ lot K X ∧ ∀ q ∈ lot K X, 0 ≤ pay M p q}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem skew_pay (h : Skew M) (p q : X → K) : pay M p q = -pay M q p := by
  unfold pay
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h i j]
  ring

theorem self_zero (h : Skew M) (p : X → K) : pay M p p = 0 := by
  linarith [skew_pay h p p]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem left_linear (M : Margin X K) (p r q : X → K) (a b : K) :
    pay M (a • p + b • r) q = a * pay M p q + b * pay M r q := by
  simp only [pay, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem right_linear (M : Margin X K) (p q r : X → K) (a b : K) :
    pay M p (a • q + b • r) = a * pay M p q + b * pay M p r := by
  simp only [pay, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- §5. In a finite symmetric zero-sum game the maximin value is zero. -/
theorem exists_ML [Nonempty X] {M : Margin X ℝ} (h : Skew M) : (ML M).Nonempty := by
  have hr (y : X → ℝ) : Continuous (fun x => pay M y x) :=
    continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j)
  have hl (x : X → ℝ) : Continuous (fun y => pay M y x) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun _ _ =>
      ((continuous_apply i).mul continuous_const).mul continuous_const
  have hc (y : X → ℝ) : ConvexOn ℝ (simplex X) (fun x => pay M y x) := by
    refine ⟨convex X, ?_⟩
    intro p _ q _ a b _ _ _
    exact (right_linear M y p q a b).le
  have hd (x : X → ℝ) : ConcaveOn ℝ (simplex X) (fun y => pay M y x) := by
    refine ⟨convex X, ?_⟩
    intro p _ q _ a b _ _ _
    exact (left_linear M p q x a b).ge
  obtain ⟨a, ha, b, hb, saddle⟩ :=
    Sion.exists_isSaddlePointOn (f := fun x y => pay M y x)
      (nonempty X) (convex X) (compact X)
      (fun y _ => (hr y).continuousOn.lowerSemicontinuousOn)
      (fun y _ => (hc y).quasiconvexOn) (convex X) (nonempty X) (compact X)
      (fun x _ => (hl x).continuousOn.upperSemicontinuousOn)
      (fun x _ => (hd x).quasiconcaveOn)
  refine ⟨b,hb,fun q hq => ?_⟩
  exact (self_zero h a) ▸ saddle q hq a ha

/-- Appendix C, Lemma 2, convex-valuedness clause. -/
theorem convex_ML (M : Margin X ℝ) : Convex ℝ (ML M) := by
  intro p hp r hr a b ha hb hab
  refine ⟨convex X hp.1 hr.1 ha hb hab, fun q hq => ?_⟩
  rw [left_linear]
  exact add_nonneg (mul_nonneg ha (hp.2 q hq)) (mul_nonneg hb (hr.2 q hq))

/-- Appendix C, Lemma 3, population consistency at the margin-matrix level. -/
theorem population (M N : Margin X K) (p : X → K) (hp : p ∈ ML M) (hp' : p ∈ ML N)
    (a : K) (ha : a ∈ Set.Icc 0 1) : p ∈ ML (a • M + (1-a) • N) := by
  refine ⟨hp.1, fun q hq => ?_⟩
  have e : pay (a • M + (1-a) • N) p q = a * pay M p q + (1-a) * pay N p q := by
    simp only [pay, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact add_nonneg (mul_nonneg ha.1 (hp.2 q hq))
    (mul_nonneg (sub_nonneg.mpr ha.2) (hp'.2 q hq))
end BBS2016
