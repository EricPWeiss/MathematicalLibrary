module

public import MathematicalLibrary.Papers.Sauermann2022.FiniteTrials

/-! Sauermann, arXiv:2203.13713v1, pp. 1–2 and 10.
A ranking sends each alternative to its position, numbered from zero. -/
@[expose] public section
noncomputable section
open Finset
namespace Sauermann2022
abbrev Ranking (n : ℕ) := Equiv.Perm (Fin n)
abbrev Profile (n k : ℕ) := Fin (2 * k - 1) → Ranking n

variable {n k : ℕ} [NeZero n]

def top (r : Ranking n) : Fin n := r.symm 0

def votersFor (r : Profile n k) (a b : Fin n) :=
  univ.filter fun v => r v a < r v b

def CW (r : Profile n k) (a : Fin n) : Prop :=
  ∀ b, b ≠ a → k ≤ (votersFor r a b).card

omit [NeZero n] in
theorem unique_CW (hk : 0 < k) (r : Profile n k) {a b : Fin n}
    (ha : CW r a) (hb : CW r b) : a = b := by
  by_contra h
  have hd : Disjoint (votersFor r a b) (votersFor r b a) :=
    disjoint_left.mpr fun _ hi hj => lt_asymm (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hc := card_le_univ (votersFor r a b ∪ votersFor r b a)
  rw [card_union_of_disjoint hd, Fintype.card_fin] at hc
  have h₁ := ha b (Ne.symm h)
  have := hb a h
  omega

theorem top_count (hk : 0 < k) (r : Profile n k) (a : Fin n) :
    (misses (fun σ => top σ = a) r).card < k ↔
    k ≤ (univ.filter fun v => top (r v) = a).card := by
  have h := card_filter_add_card_filter_not (s := univ) (fun v => top (r v) = a)
  rw [card_univ, Fintype.card_fin] at h
  have he : misses (fun σ => top σ = a) r = univ.filter (fun v => ¬ top (r v) = a) := by
    ext
    simp [misses]
  rw [he]
  omega

theorem top_majority (hk : 0 < k) (r : Profile n k) (a : Fin n)
    (ha : (misses (fun σ => top σ = a) r).card < k) : CW r a := by
  intro b hb
  apply ((top_count hk r a).mp ha).trans
  apply card_le_card
  intro v hv
  have ht := (mem_filter.mp hv).2
  have h0 : r v a = 0 := by rw [← ht]; exact Equiv.apply_symm_apply _ _
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rw [h0]
  exact Fin.pos_iff_ne_zero.mpr fun h => hb ((r v).injective (h.trans h0.symm))

/-- Ranking starting with i, then i+1, wrapping modulo n. -/
def rotate (i : Fin n) : Ranking n := Equiv.subRight i

@[simp] theorem top_rotate (i : Fin n) : top (rotate i) = i := by
  apply (rotate i).injective
  simp [top, rotate]

/-- Only the rotation starting at a puts a ahead of its cyclic predecessor. -/
theorem predecessor (i a : Fin n) (h : rotate i a < rotate i (a - 1)) : i = a := by
  by_contra hi
  change a-i < a-1-i at h
  rw [sub_right_comm a 1 i] at h
  have h' := Fin.lt_def.mp h
  rw [Fin.val_sub_one_of_ne_zero (sub_ne_zero.mpr (Ne.symm hi))] at h'
  omega

/-- Proposition 9, deterministic equivalence. A single alternative needs no predecessor. -/
theorem cyclic_CW (hk : 0 < k) (r : Profile n k) (a : Fin n)
    (hr : ∀ v, ∃ i, r v = rotate i) :
    CW r a ↔ (misses (fun σ => top σ = a) r).card < k := by
  refine ⟨fun hw => ?_, top_majority hk r a⟩
  rw [top_count hk]
  by_cases hn : n = 1
  · subst n
    have h (v) : top (r v) = a := Subsingleton.elim _ _
    simp [h]
    omega
  have hne : a-1 ≠ a := by
    have h1 : (1 : Fin n) ≠ 0 := by
      have hn' : 1 < n := by have := NeZero.pos n; omega
      intro he
      have hv := congrArg Fin.val he
      simp [Nat.mod_eq_of_lt hn'] at hv
    exact fun h => h1 (sub_eq_self.mp h)
  refine (hw _ hne).trans (card_le_card ?_)
  intro v hv
  obtain ⟨i,hi⟩ := hr v
  have hh := (mem_filter.mp hv).2
  rw [hi] at hh
  exact mem_filter.mpr ⟨mem_univ _, by rw [hi, top_rotate, predecessor i a hh]⟩
end Sauermann2022
