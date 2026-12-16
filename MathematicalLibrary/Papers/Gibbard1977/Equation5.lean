module

public import MathematicalLibrary.Papers.Gibbard1977.Duple

/-! Gibbard (1977), p. 677. Reconstruct the residual one upward switch at a time.
The index a < b enumerates every unordered pair once. -/
@[expose] public section
noncomputable section
open Finset Function
namespace Gibbard1977
variable {m n : ℕ} {d c : Mechanism m n} {x y : Fin n} {A B : Rank n}

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def edgePart (c : Mechanism m n) (e : Edge n) := pair c e.val.1 e.val.2

def edges (c : Mechanism m n) : Mechanism m n := fun P z => ∑ e : Edge n, edgePart c e P z

private theorem one_edge (hne : x ≠ y) :
    ∃! e : Edge n, Matched x y e.val.1 e.val.2 := by
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨⟨(x,y),h⟩,.inl ⟨rfl,rfl⟩,?_⟩
    rintro ⟨⟨a,b⟩,hab⟩ he
    change Matched x y a b at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact (lt_asymm h hab).elim
  · refine ⟨⟨(y,x),h⟩,.inr ⟨rfl,rfl⟩,?_⟩
    rintro ⟨⟨a,b⟩,hab⟩ he
    change Matched x y a b at he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (lt_asymm h hab).elim
    · rfl

theorem edges_delta (hi : Ignores c) (P : Reports m n) (i : Fin m) (sw : Switch A B x y) :
    delta (edges c) P i A B y = delta c P i A B y := by
  obtain ⟨e,he,hu⟩ := one_edge sw.ne
  have hs : delta (edges c) P i A B y = ∑ f : Edge n, delta (edgePart c f) P i A B y := by
    simp only [delta, slice, edges, sum_sub_distrib]
  rw [hs,sum_eq_single_of_mem e (mem_univ e)]
  · have h : edgePart c e = pair c x y := by
      unfold edgePart
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact pair_flip c e.property.ne
    rw [h]
    exact pair_delta hi P i sw
  · intro f _ hf
    have h := pair_unchanged c P i sw f.property.ne (fun h => hf (hu f h))
    unfold delta edgePart
    rw [h,sub_self]

private theorem bottom_pair (hd : Good d) (P : Reports m n) (hne : x ≠ y) :
    pair (residual d) x y (allLast P y) y = 0 := by
  rw [pair_invariant (residual_local hd) hne _ (fun _ => Equiv.refl _)]
  have h (i : Fin m) : allLast P y i x < allLast P y i y := bottom_last _ hne
  simp only [h,↓reduceIte]
  exact residual_last hd.loc (fun _ => bottom (Equiv.refl _) x) y

theorem edges_last (hd : Good d) (P : Reports m n) (z : Fin n) :
    edges (residual d) (allLast P z) z = 0 := by
  unfold edges
  apply sum_eq_zero
  rintro ⟨⟨a,b⟩,hab⟩ _
  change a < b at hab
  change pair _ a b _ _ = 0
  by_cases ha : z = a
  · subst z; rw [pair_flip _ hab.ne]; exact bottom_pair hd P hab.ne.symm
  by_cases hb : z = b
  · subst z; exact bottom_pair hd P hab.ne
  simp [pair,ha,hb]

private theorem edges_other (hc : Good c) (P : Reports m n) (i : Fin m)
    (sw : Switch A B x y) {z : Fin n} (hx : z ≠ x) (hy : z ≠ y) :
    slice (edges c) P i A z = slice (edges c) P i B z := by
  unfold slice edges
  exact sum_congr rfl fun e _ =>
    responsive_of_localized ((pair_good hc e.property.ne).loc P i) A B x y sw z hx hy

theorem sum_pairs (hd : Good d) (P : Reports m n) (z : Fin n) :
    residual d P z = edges (residual d) P z := by
  let c := residual d
  have hc := residual_good hd
  apply replace_reports (allLast P z) P (fun Q => c Q z = edges c Q z)
    ((residual_last hd.loc P z).trans (edges_last hd P z).symm)
  intro Q i hq ih
  change Q i = bottom (P i) z at hq
  have init : slice c Q i (bottom (P i) z) z = slice (edges c) Q i (bottom (P i) z) z := by
    unfold slice
    rwa [← hq,update_eq_self]
  apply switch_induction (P := bottom (P i) z) (Q := P i)
    (fun R => slice c Q i R z = slice (edges c) Q i R z) init
  intro R S a b sw hab _ he
  have hza : z ≠ a := by
    rintro rfl
    exact lt_asymm hab (bottom_last (P i) sw.ne.symm)
  by_cases hzb : z = b
  · subst b
    have h := edges_delta (residual_ignores hd) Q i sw
    unfold delta at h
    change slice (edges c) Q i S z - slice (edges c) Q i R z =
      slice c Q i S z - slice c Q i R z at h
    linarith
  · exact (responsive_of_localized (hc.loc Q i) R S a b sw z hza hzb).symm.trans
      (he.trans (edges_other hc Q i sw hza hzb))

/-- Equation (5) of Lemma 5. -/
theorem equation5 (hd : Good d) (P : Reports m n) (z : Fin n) :
    d P z = base d P z + (∑ i, unilateralPart d i P z) +
      ∑ e : Edge n, edgePart (residual d) e P z := by
  have h := sum_pairs hd P z
  unfold edges at h
  rw [← h,residual]
  ring
end Gibbard1977
