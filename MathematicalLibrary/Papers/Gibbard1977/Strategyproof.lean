module

public import MathematicalLibrary.Papers.Gibbard1977.Localization
public import Mathlib.Tactic.Ring

/-! Gibbard (1977), Lemma 2, pp. 672–673. Strict utility scales, the
near-indicator manipulation, the perverse switch and successive switches. -/
@[expose] public section
noncomputable section
open Finset FiniteLottery
namespace Gibbard1977
variable {n : ℕ} {d : Slice n}

def Fits (P : Rank n) (u : Fin n → ℝ) : Prop :=
  ∀ a b, P a < P b ↔ u b < u a

def EU (u p : Fin n → ℝ) : ℝ := ∑ a, u a * p a

def Strategyproof (d : Slice n) : Prop :=
  ∀ P Q u, Fits P u → EU u (d Q) ≤ EU u (d P)

def Nonperverse (d : Slice n) : Prop :=
  ∀ P Q x y, Switch P Q x y → d P y ≤ d Q y

private lemma fits_of_lt {P : Rank n} {u : Fin n → ℝ}
    (h : ∀ a b, P a < P b → u b < u a) : Fits P u := by
  intro a b
  refine ⟨h a b,fun he => ?_⟩
  rcases lt_trichotomy (P a) (P b) with hl | heq | hg
  · exact hl
  · exact (he.ne (congrArg u (P.injective heq).symm)).elim
  · exact (lt_asymm he (h b a hg)).elim

/-- Construct a fitting utility in the two bands of width ε from the paper. -/
private theorem separating_scale (P : Rank n) (Z : Finset (Fin n)) (hz : Heads P Z)
    (ε : ℝ) (he : 0 < ε) :
    ∃ u, Fits P u ∧ ∀ p ∈ simplex (Fin n),
      ∑ i ∈ Z, p i ≤ EU u p ∧ EU u p < (∑ i ∈ Z, p i) + ε := by
  let base (a : Fin n) : ℝ := if a ∈ Z then 1 else 0
  let e (a : Fin n) : ℝ := ε / ((P a).val + 2 : ℝ)
  refine ⟨fun a => base a + e a, fits_of_lt ?_, fun p hp => ?_⟩
  · intro a b hab
    have h₁ : base b ≤ base a := by
      by_cases hb : b ∈ Z
      · simp [base,hb,hz a b hab hb]
      · simp [base,hb]; split <;> norm_num
    have h₂ : e b < e a := by
      apply div_lt_div_of_pos_left he (by positivity)
      exact add_lt_add_left (Nat.cast_lt.mpr (Fin.lt_def.mp hab)) _
    exact add_lt_add_of_le_of_lt h₁ h₂
  · have hsum : EU (fun a => base a + e a) p =
        (∑ i ∈ Z, p i) + ∑ i, e i * p i := by
      simp [EU, add_mul, sum_add_distrib, base, sum_ite_mem]
    have hpos : 0 ≤ ∑ i, e i * p i :=
      sum_nonneg fun i _ => mul_nonneg (by unfold e; positivity) (hp.1 i)
    have hsmall : ∑ i, e i * p i ≤ ε / 2 := by
      have hle (i) : e i ≤ ε / 2 := by
        apply div_le_div_of_nonneg_left he.le (by norm_num)
        simp
      calc
        _ ≤ ∑ i, ε / 2 * p i :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (hp.1 i)
        _ = ε / 2 := by rw [← mul_sum, hp.2, mul_one]
    rw [hsum]
    constructor <;> linarith

private theorem head_bound (hd : ∀ P, d P ∈ simplex _) (h : Strategyproof d)
    (P Q : Rank n) (Z : Finset (Fin n)) (hz : Heads P Z) :
    ∑ z ∈ Z, d Q z ≤ ∑ z ∈ Z, d P z := by
  by_contra! hlt
  obtain ⟨u,hu,he⟩ := separating_scale P Z hz _ (sub_pos.mpr hlt)
  exact (he _ (hd Q)).1.not_gt (by linarith [(he _ (hd P)).2,h P Q u hu])

theorem localized_of_SP (hd : ∀ P, d P ∈ simplex _) (h : Strategyproof d) : Localized d :=
  fun P Q Z hP hQ =>
    le_antisymm (head_bound hd h Q P Z hQ) (head_bound hd h P Q Z hP)

/-- On a switch only the two switched coordinates contribute to the change in EU. -/
theorem effect (hl : Localized d) (u : Fin n → ℝ) {P Q : Rank n} {x y : Fin n}
    (sw : Switch P Q x y) :
    EU u (d Q) - EU u (d P) = (u x - u y) * (d P y - d Q y) := by
  have h := (lemma1 d).2.mp hl
  have hpair := h.2 P Q x y sw
  have hout : (∑ z ∈ univ \ {x,y}, u z * d Q z) =
      ∑ z ∈ univ \ {x,y}, u z * d P z := by
    refine sum_congr rfl fun z hz => ?_
    have hn := (mem_sdiff.mp hz).2
    simp only [mem_insert, mem_singleton, not_or] at hn
    rw [h.1 P Q x y sw z hn.1 hn.2]
  unfold EU
  rw [separate sw.ne (mem_univ _) (mem_univ _) (fun i => u i * d Q i),
    separate sw.ne (mem_univ _) (mem_univ _) (fun i => u i * d P i), hout]
  linear_combination u x * (-hpair)

/-- Lemma 2 at a fixed voter and fixed reports by everyone else. -/
theorem lemma2 (hd : ∀ P, d P ∈ simplex _) :
    Strategyproof d ↔ Localized d ∧ Nonperverse d := by
  constructor
  · intro h
    have hl := localized_of_SP hd h
    refine ⟨hl,fun P Q x y sw => ?_⟩
    let u : Fin n → ℝ := fun a => -((P a).val : ℝ)
    have hu : Fits P u := fits_of_lt fun a b hab =>
      neg_lt_neg (Nat.cast_lt.mpr (Fin.lt_def.mp hab))
    by_contra! hv
    have hpos := mul_pos (sub_pos.mpr ((hu x y).mp sw.before)) (sub_pos.mpr hv)
    rw [← effect hl u sw] at hpos
    exact (h P Q u hu).not_gt (sub_pos.mp hpos)
  · rintro ⟨hl,hn⟩ P Q u hu
    apply switch_induction (P := P) (Q := Q) (fun R => EU u (d R) ≤ EU u (d P)) le_rfl
    intro R S x y sw hxy _ ih
    refine le_trans (sub_nonpos.mp ?_) ih
    rw [effect hl u sw]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((hu x y).mp hxy).le)
      (sub_nonpos.mpr (hn R S x y sw))
end Gibbard1977
