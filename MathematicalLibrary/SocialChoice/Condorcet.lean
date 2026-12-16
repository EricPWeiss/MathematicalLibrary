module

public import MathematicalLibrary.Papers.BrandlBrandtSeedig2016.Profiles
public import MathematicalLibrary.Papers.Sauermann2022.Theorem2

/-! Cross-paper consequences, separate from the paper replications.
Strict rankings and 2k−1 voters rule out a tied comparison between distinct options.
Use counts for margins. Dividing all entries by electorate size preserves the sign. -/
@[expose] public section
noncomputable section
open Finset BBS2016 Sauermann2022
namespace SocialChoiceBridge
variable {n k : ℕ}

def counts (r : Profile n k) (a b : Fin n) : ℚ :=
  ((votersFor r a b).card : ℚ) - (votersFor r b a).card

def dirac (a b : Fin n) : ℚ := if b = a then 1 else 0

theorem skew_counts (r : Profile n k) : Skew (counts r) := by
  intro a b
  exact (neg_sub _ _).symm

theorem as_margin (r : Profile n k) :
    counts r = margin (fun _ => 1) (fun i a => (r i a).val) := by
  funext a b
  simp only [counts, votersFor, margin, one_mul, sum_sub_distrib, ← sum_filter,
    Fin.lt_def, sum_const, nsmul_eq_mul, mul_one]

theorem total_votes (r : Profile n k) {a b : Fin n} (hab : b ≠ a) :
    (votersFor r a b).card + (votersFor r b a).card = 2 * k - 1 := by
  have he : votersFor r b a = univ.filter (fun v => ¬ r v a < r v b) := by
    ext v
    simp [votersFor, not_lt, le_iff_lt_or_eq, hab]
  rw [he, votersFor, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

theorem strict_margin (r : Profile n k) {a b : Fin n} (hab : b ≠ a) (hk : 0 < k) :
    k ≤ (votersFor r a b).card ↔ 0 < counts r a b := by
  rw [counts, sub_pos, Nat.cast_lt]
  have := total_votes r hab
  omega

theorem pure_iff (r : Profile n k) (a : Fin n) :
    dirac a ∈ ML (counts r) ↔ CW r a := by
  rw [columns]
  have hsum (b : Fin n) : (∑ i, dirac a i * counts r i b) = counts r a b := by
    simp [dirac]
  simp_rw [hsum]
  constructor
  · rintro ⟨_,h⟩ b hb
    have ht := total_votes r hb
    have hc := h b
    rw [counts, sub_nonneg, Nat.cast_le] at hc
    omega
  · intro h
    refine ⟨⟨fun i => by unfold dirac; split <;> simp, by simp [dirac]⟩, fun b => ?_⟩
    by_cases hb : b = a
    · simp [counts,hb]
    have ht := total_votes r hb
    have hv := h b hb
    rw [counts, sub_nonneg, Nat.cast_le]
    omega

theorem unique_maximal_of_CW (hk : 0 < k) (r : Profile n k) (a : Fin n) (ha : CW r a) :
    ML (counts r) = {dirac a} := by
  ext q
  constructor
  · intro hq
    obtain ⟨⟨hp,ht⟩,hc⟩ := (columns q).mp hq
    have hn (i : Fin n) : counts r i a ≤ 0 := by
      by_cases h : i = a
      · simp [counts,h]
      rw [skew_counts r i a]
      exact neg_nonpos.mpr ((strict_margin r h hk).mp (ha i h)).le
    have hnp (i) (_ : i ∈ univ) : q i * counts r i a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hp i) (hn i)
    have hzero := (sum_eq_zero_iff_of_nonpos hnp).mp (le_antisymm (sum_nonpos hnp) (hc a))
    have hout (i) (hi : i ≠ a) : q i = 0 := by
      have hlt := (strict_margin r hi hk).mp (ha i hi)
      exact (mul_eq_zero.mp (hzero i (mem_univ _))).resolve_right
        (by rw [skew_counts r i a]; exact neg_ne_zero.mpr hlt.ne')
    rw [sum_eq_single a (fun i _ => hout i) (by simp)] at ht
    change q = dirac a
    funext i
    by_cases hi : i = a
    · simp [dirac, hi, ht]
    · simp [dirac, hi, hout i hi]
  · rintro rfl
    exact (pure_iff r a).mpr ha

def pureProb (k : ℕ) (μ : Law (Ranking n)) : ℝ :=
  prob (μ.iid (2 * k - 1)) fun r => ∃ a, dirac a ∈ ML (counts r)

theorem pureProb_eq (k : ℕ) (μ : Law (Ranking n)) : pureProb k μ = winProb k μ := by
  apply prob_eq_on_support
  intro r _
  exact exists_congr fun a => pure_iff r a

theorem sharp_pure_bound [NeZero n] (hk : 0 < k) (μ : Law (Ranking n)) :
    bound n k ≤ pureProb k μ ∧ pureProb k (cyclic n) = bound n k := by
  rw [pureProb_eq, pureProb_eq]
  exact theorem2 hk μ
end SocialChoiceBridge
