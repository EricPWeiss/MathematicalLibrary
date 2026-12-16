module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import MathematicalLibrary.Papers.Sauermann2022.Tail
public import MathematicalLibrary.Papers.FiniteLottery

/-! Sauermann, arXiv:2203.13713v1, Proposition 7, pp. 15–16.
Keep the minimizer and its two-coordinate variation explicit. -/
@[expose] public section
noncomputable section
open Finset Set Filter
open scoped Topology
namespace Sauermann2022

variable {k n : ℕ}

private theorem lower_half (hk : 0 < k) [NeZero n] (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) (1 / 2)) (hs : ∑ i, x i = 1) :
    n * p k (1/n) ≤ ∑ i, p k (x i) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hw : ∑ _i : Fin n, (1:ℝ)/n = 1 := by simp [hn.ne']
  have h := (lemma13 hk).map_sum_le (p := x) (fun _ _ => by positivity) hw (fun i _ => hx i)
  simp only [smul_eq_mul, ← mul_sum, hs, mul_one] at h
  rw [one_div (n:ℝ), ← div_eq_inv_mul] at h
  simpa [one_div] using (le_div_iff₀' hn).mp h

private lemma vanish {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hk : 0 < k)
    (s : Finset (Fin n)) (hz : ∑ i ∈ s, x i = 0) : ∑ i ∈ s, p k (x i) = 0 := by
  have h := (sum_eq_zero_iff_of_nonneg (fun i _ => hx i)).mp hz
  exact sum_eq_zero fun i hi => by rw [h i hi, p_zero hk]

private lemma split_pair (f : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    ∑ a, f a = f j + (f i + ∑ a ∈ (Finset.univ.erase j).erase i, f a) := by
  rw [add_sum_erase _ f (show i ∈ Finset.univ.erase j by simp [h]),
      add_sum_erase _ f (mem_univ j)]

/-- At the minimizer, the coordinates in the interior case must sum to one. -/
private theorem stationary (hk : 2 ≤ k) (x : Fin n → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hs : ∑ a, x a = 1)
    (hmin : ∀ y : Fin n → ℝ, (∀ a, 0 ≤ y a) → ∑ a, y a = 1 →
      ∑ a, p k (x a) ≤ ∑ a, p k (y a))
    {i j : Fin n} (hij : i ≠ j) (hi : 0 < x i) (hj : 1/2 < x j) :
    x i + x j = 1 := by
  have hk' : 0 < k := by omega
  let s := (Finset.univ.erase j).erase i
  have hpair : x i + x j ≤ 1 := by
    rw [split_pair x hij] at hs
    linarith [show 0 ≤ ∑ a ∈ (Finset.univ.erase j).erase i, x a from
      sum_nonneg fun a _ => hx a]
  let c := x i + x j
  let rest := ∑ a ∈ s, p k (x a)
  let g := fun t => p k t + rest + p k (c-t)
  have hc : c - x i = x j := by unfold c; ring
  have loc : IsLocalMin g (x i) := by
    have hI : Icc 0 c ∈ 𝓝 (x i) := Icc_mem_nhds hi (by unfold c; linarith)
    filter_upwards [hI] with t ht
    let y : Fin n → ℝ := fun a => if a = i then t else if a = j then c-t else x a
    have hy : ∀ a, 0 ≤ y a := by
      intro a
      unfold y
      split_ifs
      · exact ht.1
      · exact sub_nonneg.mpr ht.2
      · exact hx a
    have outside (a) (ha : a ∈ s) : y a = x a := by
      simp only [s, mem_erase] at ha
      simp [y, ha.1, ha.2.1]
    have yi : y i = t := by simp [y]
    have yj : y j = c-t := by simp [y, hij.symm]
    have hsy : ∑ a, y a = 1 := by
      rw [split_pair y hij, yi, yj, sum_congr (s₁ := s) rfl outside]
      rw [split_pair x hij] at hs
      unfold c
      linarith
    have hm := hmin y hy hsy
    have hp : ∑ a ∈ s, p k (y a) = rest :=
      sum_congr rfl fun a ha => by rw [outside a ha]
    rw [split_pair (fun a => p k (x a)) hij, split_pair (fun a => p k (y a)) hij,
      hp, yi, yj] at hm
    change g (x i) ≤ g t
    unfold g
    rw [hc]
    change p k (x j) + (p k (x i) + rest) ≤ _ at hm
    linarith
  have h₁ := (lemma12 hk' (x i)).add_const rest
  have h₂ := (lemma12 hk' (c-x i)).comp (x i) ((hasDerivAt_id' (x i)).const_sub c)
  have h0 := loc.hasDerivAt_eq_zero (h₁.add h₂)
  simp only [hc, mul_neg, mul_one, ← sub_eq_add_neg, ← mul_sub] at h0
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (coef_pos k).ne')
  have hq := (pow_left_inj₀ (mul_nonneg (hx i) (by linarith))
    (mul_nonneg (hx j) (by linarith)) (show k-1 ≠ 0 by omega)).mp he
  have hf : (x i - x j)*(x i + x j - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with ha | ha
  · linarith
  · linarith

/-- Proposition 7. Minimize the sum of majority probabilities on the simplex. -/
theorem proposition7 (hk : 0 < k) [NeZero n] (z : Fin n → ℝ)
    (hz : ∀ a, 0 ≤ z a) (hsz : ∑ a, z a = 1) :
    n * p k (1/n) ≤ ∑ a, p k (z a) := by
  have hn : 0 < n := NeZero.pos n
  by_cases hk1 : k = 1
  · subst k
    have hp (x : ℝ) : p 1 x = x := by simp [p, term]
    simp_rw [hp, hsz]
    exact le_of_eq (by field_simp)
  have hc : Continuous (fun y : Fin n → ℝ => ∑ a, p k (y a)) :=
    continuous_finsetSum _ fun a _ => (p_continuous hk).comp (continuous_apply a)
  obtain ⟨x, ⟨hx,hs⟩, hm⟩ := (FiniteLottery.compact (Fin n)).exists_isMinOn
    ⟨z, hz, hsz⟩ hc.continuousOn
  refine le_trans ?_ (hm (show z ∈ _ from ⟨hz, hsz⟩))
  by_cases half : ∀ a, x a ≤ 1/2
  · exact lower_half hk x (fun a => ⟨hx a, half a⟩) hs
  push Not at half
  obtain ⟨j,hj⟩ := half
  have hrest := add_sum_erase Finset.univ x (mem_univ j)
  rw [hs] at hrest
  refine (lemma14 hk hn).trans ?_
  change 1 ≤ ∑ a, p k (x a)
  by_cases h1 : x j = 1
  · rw [← add_sum_erase _ (fun a => p k (x a)) (mem_univ j), h1, p_one hk,
        vanish hx hk _ (by linarith)]
    simp
  obtain ⟨i, hi, hxi⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ a ∈ Finset.univ.erase j, x a ≠ 0 by intro h; apply h1; linarith)
  have hij := (mem_erase.mp hi).1
  have he := stationary (by omega : 2 ≤ k) x hx hs
    (fun y hy hy' => hm (show y ∈ _ from ⟨hy,hy'⟩)) hij (lt_of_le_of_ne (hx i) (Ne.symm hxi)) hj
  rw [split_pair x hij] at hs
  rw [split_pair (fun a => p k (x a)) hij, vanish hx hk _ (by linarith),
    add_zero, show x i = 1-x j by linarith, lemma11 hk]
end Sauermann2022
