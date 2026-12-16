module

public import MathematicalLibrary.Papers.Sauermann2022.Tail
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm

/-! The biased coin calculation used in both proofs on pp. 10–11.
The product law is an actual finite sum over all outcomes, including zero-mass ones.
These intermediary counting lemmas expand the paper's independence step. -/
@[expose] public section
noncomputable section
open Finset
namespace Sauermann2022
variable {Ω : Type} [Fintype Ω] {m k : ℕ}

structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

def Law.iid (μ : Law Ω) (m : ℕ) : Law (Fin m → Ω) where
  mass r := ∏ i, μ.mass (r i)
  nonneg r := prod_nonneg fun i _ => μ.nonneg (r i)
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) a => μ.mass a)]
    simp [μ.total]

open scoped Classical in
def prob (μ : Law Ω) (E : Ω → Prop) : ℝ :=
  ∑ a, if E a then μ.mass a else 0

theorem prob_ite (μ : Law Ω) (E : Ω → Prop) [DecidablePred E] :
    prob μ E = ∑ a, if E a then μ.mass a else 0 := by
  unfold prob
  exact sum_congr rfl fun a _ => by split_ifs <;> rfl

theorem prob_mono (μ : Law Ω) {E F : Ω → Prop} (h : ∀ a, E a → F a) :
    prob μ E ≤ prob μ F := by
  unfold prob
  refine sum_le_sum fun a _ => ?_
  split_ifs with hE hF hF
  · exact le_rfl
  · exact (hF (h a hE)).elim
  · exact μ.nonneg a
  · exact le_rfl

theorem prob_eq_on_support (μ : Law Ω) {E F : Ω → Prop}
    (h : ∀ a, μ.mass a ≠ 0 → (E a ↔ F a)) : prob μ E = prob μ F := by
  unfold prob
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : μ.mass a = 0
  · simp [ha]
  · have he := h a ha
    split_ifs <;> first | rfl | tauto

/-- Addition over mutually exclusive winners. -/
theorem prob_exists {X : Type} [Fintype X] (μ : Law Ω) (E : X → Ω → Prop)
    (hu : ∀ a i j, E i a → E j a → i = j) :
    prob μ (fun a => ∃ i, E i a) = ∑ i, prob μ (E i) := by
  classical
  unfold prob
  rw [sum_comm (s := (univ : Finset X))]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : ∃ i, E i a
  · rw [ite_eq_left h]
    obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i, ite_eq_left hi]
    · exact fun j _ hji => ite_eq_right fun hj => hji (hu a j i hj hi)
    · simp
  · push Not at h
    simp [h]

open scoped Classical in
def misses (E : Ω → Prop) (r : Fin m → Ω) : Finset (Fin m) :=
  univ.filter fun i => ¬ E (r i)

/-- Probability of one specified set of tails. -/
private theorem pattern_prob (μ : Law Ω) (E : Ω → Prop) (s : Finset (Fin m)) :
    prob (μ.iid m) (fun r => misses E r = s) =
      (1-prob μ E)^s.card * (prob μ E)^(m-s.card) := by
  classical
  let f := fun i a => if (i ∈ s ↔ ¬ E a) then μ.mass a else 0
  have split (r : Fin m → Ω) :
      (if misses E r = s then (μ.iid m).mass r else 0) = ∏ i, f i (r i) := by
    by_cases h : misses E r = s
    · rw [ite_eq_left h]
      change (∏ i, μ.mass (r i)) = _
      apply prod_congr rfl
      intro i _
      have hi : i ∈ s ↔ ¬ E (r i) := by rw [← h]; simp [misses]
      exact (ite_eq_left hi).symm
    · rw [ite_eq_right h]
      have he : ¬ ∀ i, (i ∈ s ↔ ¬ E (r i)) := by
        intro hall
        apply h
        ext i
        simp [misses, hall i]
      obtain ⟨i,hi⟩ := not_forall.mp he
      exact (prod_eq_zero (mem_univ i) (show f i (r i) = 0 from ite_eq_right hi)).symm
  have hf (i : Fin m) : (∑ a, f i a) = if i ∈ s then 1-prob μ E else prob μ E := by
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, eq_sub_iff_add_eq, prob, ← sum_add_distrib, ← μ.total]
      apply sum_congr rfl
      intro a _
      by_cases h : E a <;> simp [f, hi, h]
    · simp [f, hi, prob]
  rw [prob_ite]
  simp_rw [split]
  rw [← Fintype.prod_sum f]
  simp_rw [hf]
  rw [prod_ite (fun _ => 1-prob μ E) (fun _ => prob μ E)]
  have h1 : univ.filter (fun i => i ∈ s) = s := by ext; simp
  have h2 : univ.filter (fun i => i ∉ s) = sᶜ := by ext; simp
  rw [h1, h2, prod_const, prod_const, card_compl, Fintype.card_fin]

private theorem count_prob (μ : Law Ω) (E : Ω → Prop) (m j : ℕ) :
    prob (μ.iid m) (fun r => (misses E r).card = j) = term m j (prob μ E) := by
  classical
  let S := powersetCard j (univ : Finset (Fin m))
  calc
    _ = ∑ s ∈ S, prob (μ.iid m) (fun r => misses E r = s) := by
      simp_rw [prob_ite]
      rw [sum_comm (s := S)]
      refine sum_congr rfl fun r _ => ?_
      simp [S, mem_powersetCard]
    _ = ∑ _s ∈ S, (1-prob μ E)^j * (prob μ E)^(m-j) := by
      apply sum_congr rfl
      intro s hs
      rw [pattern_prob, (mem_powersetCard.mp hs).2]
    _ = _ := by simp [S, card_powersetCard, term]; ring

/-- At most k-1 tails in 2k-1 independent trials. -/
theorem coin (μ : Law Ω) (E : Ω → Prop) (k : ℕ) :
    prob (μ.iid (2 * k - 1)) (fun r => (misses E r).card < k) = p k (prob μ E) := by
  classical
  unfold p
  simp_rw [← count_prob μ E]
  simp_rw [prob_ite]
  rw [sum_comm (s := range k)]
  apply sum_congr rfl
  intro r _
  simp
end Sauermann2022
