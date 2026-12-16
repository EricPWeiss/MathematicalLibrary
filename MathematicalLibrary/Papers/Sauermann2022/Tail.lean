module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Choose.Sum

/-! Lisa Sauermann, arXiv:2203.13713v1, §3 (p. 9) and §4.3 (pp. 14–15).
The index counts tails. All real derivatives below are unrestricted. -/
@[expose] public section
noncomputable section
open Finset Set
namespace Sauermann2022

def term (m j : ℕ) (x : ℝ) : ℝ :=
  (m.choose j : ℝ) * x ^ (m - j) * (1 - x) ^ j

def p (k : ℕ) (x : ℝ) : ℝ := ∑ j ∈ range k, term (2 * k - 1) j x

variable {k : ℕ}

theorem p_zero (hk : 0 < k) : p k 0 = 0 := by
  apply sum_eq_zero
  intro j hj
  have := mem_range.mp hj
  simp [term, zero_pow (show 2 * k - 1-j ≠ 0 by omega)]

/-- Lemma 11. Reflect the second half of the binomial expansion. -/
theorem lemma11 (hk : 0 < k) (x : ℝ) : p k x + p k (1-x) = 1 := by
  let m := 2 * k - 1
  have hm : m+1 = k+k := by unfold m; omega
  have h : (∑ j ∈ range (m+1), term m j x) = 1 := by
    calc
      _ = ((1-x)+x)^m := by
        rw [add_pow]
        apply sum_congr rfl
        intro j _
        unfold term
        ring
      _ = 1 := by simp
  rw [hm, sum_range_add] at h
  unfold p
  rw [← sum_range_reflect (fun j => term (2 * k - 1) j (1-x)) k]
  refine Eq.trans ?_ h
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  change term m (k-1-j) (1-x) = term m (k+j) x
  rw [show k-1-j = m-(k+j) by omega]
  have hle : k+j ≤ m := by omega
  rw [term, term, Nat.choose_symm hle, Nat.sub_sub_self hle, sub_sub_cancel]
  ring

theorem p_one (hk : 0 < k) : p k 1 = 1 := by
  simpa [p_zero hk] using lemma11 hk 0

theorem p_half (hk : 0 < k) : p k (1/2) = 1/2 := by
  have h := lemma11 hk (1/2)
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  linarith

/-- The positive contribution of summand j to the derivative. -/
private def d (m j : ℕ) (x : ℝ) : ℝ :=
  ((m.choose j : ℝ) * (↑(m-j) : ℝ)) * x^(m-j-1) * (1-x)^j

/-- Lemma 12, adjacent cancellation via (j+1) C(m,j+1) = (m-j) C(m,j). -/
private theorem partial_deriv (m j : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∑ i ∈ range (j+1), term m i y) (d m j x) x := by
  induction j with
  | zero =>
    simpa [term, d] using! (hasDerivAt_id' x).pow m
  | succ j ih =>
    have ht : HasDerivAt (term m (j+1)) (d m (j+1) x - d m j x) x := by
      have hd := (((hasDerivAt_id' x).pow (m-(j+1))).const_mul
        (m.choose (j+1) : ℝ)).mul (((hasDerivAt_id' x).const_sub 1).pow (j+1))
      have hc : (m.choose j : ℝ) * ↑(m-j) = (m.choose (j+1) : ℝ) * ↑(j+1) := by
        exact_mod_cast (Nat.choose_succ_right_eq m j).symm
      convert hd using 1
      · rfl
      unfold d
      rw [hc]
      simp only [Nat.sub_sub]
      simp only [Nat.add_sub_cancel, Pi.pow_apply, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [sum_range_succ (fun i => term m i _) (j+1)]
    simpa only [add_sub_cancel] using! ih.add ht

def coef (k : ℕ) : ℝ := ((2 * k - 1).factorial : ℝ) / ((k-1).factorial : ℝ)^2

theorem coef_pos (k : ℕ) : 0 < coef k := by
  unfold coef
  have h1 : 0 < ((2 * k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : 0 < ((k-1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  positivity

/-- Lemma 12. The only uncancelled term is j = k-1. -/
theorem lemma12 (hk : 0 < k) (x : ℝ) :
    HasDerivAt (p k) (coef k * (x * (1-x))^(k-1)) x := by
  have h := partial_deriv (2 * k - 1) (k-1) x
  rw [Nat.sub_add_cancel hk] at h
  have he : 2 * k - 1-(k-1) = k := by omega
  have hc := Nat.choose_mul_factorial_mul_factorial (show k-1 ≤ 2 * k - 1 by omega)
  rw [he] at hc
  have hf : k.factorial = k * (k-1).factorial := by
    simpa [Nat.sub_add_cancel hk] using Nat.factorial_succ (k-1)
  rw [hf] at hc
  have hc' : (((2 * k - 1).choose (k-1) : ℝ) * k) = coef k := by
    unfold coef
    apply (eq_div_iff (pow_ne_zero 2 (by exact_mod_cast Nat.factorial_ne_zero (k-1)))).2
    rw [← hc]
    push_cast
    ring
  rwa [d, he, hc', mul_assoc (coef k), ← mul_pow] at h

theorem p_continuous (hk : 0 < k) : Continuous (p k) :=
  continuous_iff_continuousAt.mpr fun x => (lemma12 hk x).continuousAt

/-- Lemma 13. The derivative increases on the lower half of the unit interval. -/
theorem lemma13 (hk : 0 < k) : ConvexOn ℝ (Icc 0 (1/2)) (p k) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (p_continuous hk).continuousOn
    (fun x _ => (lemma12 hk x).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  have hx' : x ∈ Icc (0:ℝ) (1/2) := interior_subset hx
  have hy' : y ∈ Icc (0:ℝ) (1/2) := interior_subset hy
  rw [(lemma12 hk x).deriv, (lemma12 hk y).deriv]
  apply mul_le_mul_of_nonneg_left _ (coef_pos k).le
  apply pow_le_pow_left₀ (mul_nonneg hx'.1 (by linarith [hx'.2]))
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 1-x-y by linarith [hx'.2,hy'.2])]

/-- Lemma 14. Jensen between 0 and 1/2 with weight 2/n. -/
theorem lemma14 (hk : 0 < k) {n : ℕ} (hn : 0 < n) : n * p k (1/n) ≤ (1:ℝ) := by
  by_cases h : n = 1
  · simp [h, p_one hk]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by positivity
  have ha : 2/(n:ℝ) ≤ 1 := (div_le_one hn0).mpr hn'
  have hh := @(lemma13 hk).2 (1/2) (by constructor <;> norm_num)
    0 (by constructor <;> norm_num) (2/n) (1-2/n)
    (by positivity) (sub_nonneg.mpr ha) (by ring)
  simp only [smul_eq_mul, p_zero hk, p_half hk, mul_zero, add_zero,
    show (2:ℝ)/n * (1/2) = 1/n by ring] at hh
  exact (le_div_iff₀' hn0).mp hh
end Sauermann2022
