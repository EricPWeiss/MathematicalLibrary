module

public import MathematicalLibrary.Papers.Sauermann2022.Optimization
public import MathematicalLibrary.Papers.Sauermann2022.Rankings

/-! Sauermann, *On the probability of a Condorcet winner among a large number
of alternatives*, arXiv:2203.13713v1. Proof in §3, equations (1.2) and (3.1). -/
@[expose] public section
noncomputable section
open Finset
namespace Sauermann2022
variable {k n : ℕ} [NeZero n]

def winProb (k : ℕ) (μ : Law (Ranking n)) : ℝ :=
  prob (μ.iid (2 * k - 1)) fun r => ∃ a, CW r a

def topProb (μ : Law (Ranking n)) (a : Fin n) := prob μ fun σ => top σ = a

theorem topProb_sum (μ : Law (Ranking n)) : ∑ a, topProb μ a = 1 := by
  unfold topProb
  simp_rw [prob_ite]
  rw [sum_comm]
  simpa using μ.total

/-- Proposition 8. Count top majorities, then add the disjoint winning probabilities. -/
theorem proposition8 (hk : 0 < k) (μ : Law (Ranking n)) :
    n * p k (1/n) ≤ winProb k μ := by
  have hn (a) : 0 ≤ topProb μ a := by
    rw [topProb, prob_ite]
    exact sum_nonneg fun σ _ => ite_nonneg (μ.nonneg σ) le_rfl
  refine (proposition7 hk _ hn (topProb_sum μ)).trans ?_
  rw [winProb, prob_exists _ (fun a r => CW r a) (fun r _ _ => unique_CW hk r)]
  apply sum_le_sum
  intro a _
  unfold topProb
  rw [← coin μ (fun σ => top σ = a)]
  exact prob_mono _ fun r => top_majority hk r a

/-- Uniform on the n cyclic rankings, zero elsewhere. -/
def cyclic (n : ℕ) [NeZero n] : Law (Ranking n) where
  mass σ := ∑ i : Fin n, if rotate i = σ then (1:ℝ)/n else 0
  nonneg σ := sum_nonneg fun _ _ => ite_nonneg (by positivity) le_rfl
  total := by
    rw [sum_comm]
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    simp [hn]

theorem cyclic_top (a : Fin n) : topProb (cyclic n) a = 1/n := by
  rw [topProb, prob_ite]
  change (∑ σ : Ranking n, if top σ = a then
    ∑ i : Fin n, (if rotate i = σ then (1:ℝ)/n else 0) else 0) = _
  simp_rw [Finset.ite_sum_zero]
  rw [sum_comm]
  have h (i : Fin n) : (∑ σ : Ranking n, if top σ = a then
      (if rotate i = σ then (1:ℝ)/n else 0) else 0) =
      if i = a then (1:ℝ)/n else 0 := by
    rw [sum_eq_single (rotate i)]
    · simp
    · intro σ _ hs
      simp [Ne.symm hs]
    · simp
  simp_rw [h]
  simp

theorem cyclic_support (r : Profile n k) (hr : ((cyclic n).iid (2 * k - 1)).mass r ≠ 0) :
    ∀ v, ∃ i, r v = rotate i := by
  intro v
  have h : (cyclic n).mass (r v) ≠ 0 :=
    (prod_ne_zero_iff.mp (show ∏ i, (cyclic n).mass (r i) ≠ 0 from hr)) v (mem_univ v)
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (show
    (∑ i : Fin n, if rotate i = r v then (1:ℝ)/n else 0) ≠ 0 from h)
  exact ⟨i, (of_not_not fun hn => hi (ite_eq_right hn)).symm⟩

/-- Proposition 9. On cyclic profiles the sufficient event is also necessary. -/
theorem proposition9 (hk : 0 < k) (n : ℕ) [NeZero n] :
    winProb k (cyclic n) = n * p k (1/n) := by
  rw [winProb, prob_exists _ (fun a r => CW r a) (fun r _ _ => unique_CW hk r)]
  have hw (a : Fin n) : prob ((cyclic n).iid (2 * k - 1)) (fun r => CW r a) = p k (1/n) := by
    rw [← cyclic_top a, topProb, ← coin (cyclic n) (fun σ => top σ = a)]
    exact prob_eq_on_support _ fun r hr => cyclic_CW hk r a (cyclic_support r hr)
  simp_rw [hw]
  simp

/-- Formula (1.2), using reciprocal powers to avoid a negative natural exponent. -/
def bound (n k : ℕ) : ℝ :=
  ((n:ℝ)^(2*k-2))⁻¹ * ∑ j ∈ range k, ((2 * k - 1).choose j : ℝ) * (n-1 : ℝ)^j

theorem eq31 (hk : 0 < k) (n : ℕ) [NeZero n] : bound n k = n * p k (1/n) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [bound, p, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [term, show 1 - 1/(n:ℝ) = (n-1)/n by field_simp, div_pow, div_pow, one_pow]
  have hpow : (n:ℝ)^(2 * k - 1-j) * n^j = (n:ℝ)^(2*k-2) * n := by
    rw [← pow_add, ← pow_succ, show 2 * k - 1-j+j = 2*k-2+1 by omega]
  field_simp
  linear_combination ((2 * k - 1).choose j : ℝ) * ((n:ℝ)-1)^j * hpow

/-- Both claims of Theorem 2. No regularity, uniformity or large-n assumption on μ. -/
theorem theorem2 (hk : 0 < k) (μ : Law (Ranking n)) :
    bound n k ≤ winProb k μ ∧ winProb k (cyclic n) = bound n k := by
  rw [eq31 hk]
  exact ⟨proposition8 hk μ, proposition9 hk n⟩
end Sauermann2022
