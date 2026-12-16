module

public import MathematicalLibrary.Papers.BrandlBrandtSeedig2016.Maximal
public import Mathlib.Tactic.FieldSimp

/-! Brandl, Brandt & Seedig (2016), Appendix C.1, Lemma 3, pp. 24–25.
C indexes outsiders, B the component, and none the collapsed component.
The premise is the block matrix displayed by the authors. -/
@[expose] public section
noncomputable section
open Finset FiniteLottery
namespace BBS2016
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {C B : Type} [Fintype C] [Fintype B]

def block (A : Margin (Option C) K) (D : Margin B K) : Margin (C ⊕ B) K
  | .inl i, .inl j => A (some i) (some j)
  | .inl i, .inr _ => A (some i) none
  | .inr _, .inl j => A none (some j)
  | .inr i, .inr j => D i j

def compose (p : Option C → K) (u : B → K) : C ⊕ B → K
  | .inl i => p (some i)
  | .inr i => p none * u i

theorem compose_mem {p : Option C → K} {u : B → K}
    (hp : p ∈ lot K _) (hu : u ∈ lot K _) : compose p u ∈ lot K _ := by
  refine ⟨fun i => ?_, ?_⟩
  · cases i with
    | inl i => exact hp.1 _
    | inr i => exact mul_nonneg (hp.1 _) (hu.1 _)
  · have h := hp.2
    rw [Fintype.sum_option] at h
    rw [Fintype.sum_sum_type]
    simp only [compose, ← mul_sum, hu.2, mul_one]
    rwa [add_comm]

/-- If the mass on B is zero, choose the supplied default. Otherwise divide by that mass. -/
private theorem decompose {r : C ⊕ B → K} (hr : r ∈ lot K _)
    {u₀ : B → K} (h₀ : u₀ ∈ lot K _) :
    ∃ p ∈ lot K (Option C), ∃ u ∈ lot K B,
      r = compose p u ∧ (p none = 0 → u = u₀) := by
  let t := ∑ i, r (.inr i)
  have ht : 0 ≤ t := sum_nonneg fun i _ => hr.1 _
  let p : Option C → K := fun a => a.elim t (fun i => r (.inl i))
  have hp : p ∈ lot K _ := by
    refine ⟨fun a => ?_, ?_⟩
    · cases a
      · exact ht
      · exact hr.1 _
    · rw [Fintype.sum_option, add_comm]
      have h := hr.2
      rw [Fintype.sum_sum_type] at h
      exact h
  refine ⟨p,hp,?_⟩
  by_cases hz : t = 0
  · refine ⟨u₀,h₀,?_,fun _ => rfl⟩
    funext a
    cases a with
    | inl _ => rfl
    | inr i =>
      have hi := (sum_eq_zero_iff_of_nonneg
        (fun j _ => hr.1 (.inr j))).mp hz i (mem_univ i)
      change r (.inr i) = t * u₀ i
      rw [hz,zero_mul,hi]
  · refine ⟨fun i => r (.inr i) / t, ⟨fun i => div_nonneg (hr.1 _) ht, ?_⟩,
      ?_, fun h => (hz h).elim⟩
    · simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hz
    · funext a
      cases a with
      | inl _ => rfl
      | inr i => exact (mul_div_cancel₀ _ hz).symm

/-- The block expansion of the expected margin, with both restricted lotteries normalized. -/
theorem block_pay {A : Margin (Option C) K} (hA : Skew A) (D : Margin B K)
    (p q : Option C → K) {u v : B → K} (hu : u ∈ lot K _) (hv : v ∈ lot K _) :
    pay (block A D) (compose p u) (compose q v) =
      pay A p q + p none * q none * pay D u v := by
  have h0 : A none none = 0 := by linarith [hA none none]
  let w := ∑ j, A none (some j) * q (some j)
  have out (i : C) : (∑ j, compose p u (.inl i) * block A D (.inl i) j * compose q v j) =
      ∑ j, p (some i) * A (some i) j * q j := by
    rw [Fintype.sum_sum_type, Fintype.sum_option]
    simp only [compose, block, ← mul_sum, hv.2, mul_one]
    ring
  have inside (i : B) : (∑ j, compose p u (.inr i) * block A D (.inr i) j * compose q v j) =
      (p none * w) * u i + p none * q none * (∑ j, u i * D i j * v j) := by
    rw [Fintype.sum_sum_type]
    unfold w
    simp only [compose, block, mul_sum, sum_mul]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  have collapsed : (∑ j, p none * A none j * q j) = p none * w := by
    rw [Fintype.sum_option, h0, mul_zero, zero_mul, zero_add]
    unfold w
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold pay
  rw [Fintype.sum_sum_type, Fintype.sum_option, collapsed]
  simp_rw [out, inside]
  rw [sum_add_distrib, ← mul_sum, hu.2, mul_one, ← mul_sum]
  ring

/-- Composition consistency in both directions. -/
theorem composition {A : Margin (Option C) K} {D : Margin B K}
    (hA : Skew A) (hD : Skew D) (available : (ML D).Nonempty) (r : C ⊕ B → K) :
    r ∈ ML (block A D) ↔ ∃ p ∈ ML A, ∃ u ∈ ML D, r = compose p u := by
  -- The reverse implication is the first calculation in the paper.
  apply Iff.symm
  constructor
  · rintro ⟨p,hp,u,hu,rfl⟩
    refine ⟨compose_mem hp.1 hu.1,fun s hs => ?_⟩
    obtain ⟨q,hq,v,hv,rfl,_⟩ := decompose hs hu.1
    rw [block_pay hA D p q hu.1 hv]
    exact add_nonneg (hp.2 q hq)
      (mul_nonneg (mul_nonneg (hp.1.1 _) (hq.1 _)) (hu.2 v hv))
  · intro hr
    obtain ⟨u₀,hu₀⟩ := available
    obtain ⟨p,hp,u,hu,rfl,hz⟩ := decompose hr.1 hu₀.1
    refine ⟨p,⟨hp,fun q hq => ?_⟩,u,⟨hu,fun v hv => ?_⟩,rfl⟩
    · have h := hr.2 _ (compose_mem hq hu)
      rwa [block_pay hA D p q hu hu, self_zero hD, mul_zero, add_zero] at h
    · by_cases h : p none = 0
      · rw [hz h]
        exact hu₀.2 v hv
      have hpos := lt_of_le_of_ne (hp.1 none) (Ne.symm h)
      have ht := hr.2 _ (compose_mem hp hv)
      rw [block_pay hA D p p hu hv, self_zero hA, zero_add] at ht
      exact nonneg_of_mul_nonneg_right ht (mul_pos hpos hpos)

theorem lemma3 {A : Margin (Option C) K} {D : Margin B K}
    (hA : Skew A) (hD : Skew D) (available : (ML D).Nonempty) :
    (∀ N p, p ∈ ML (block A D) → p ∈ ML N → ∀ a : K, a ∈ Set.Icc 0 1 →
      p ∈ ML (a • block A D + (1-a) • N)) ∧
    (∀ r, r ∈ ML (block A D) ↔ ∃ p ∈ ML A, ∃ u ∈ ML D, r = compose p u) :=
  ⟨population (block A D), composition hA hD available⟩
end BBS2016
