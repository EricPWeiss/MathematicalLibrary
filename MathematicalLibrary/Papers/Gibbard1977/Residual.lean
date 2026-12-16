module

public import MathematicalLibrary.Papers.Gibbard1977.Unilateral

/-! Gibbard (1977), Lemma 5, p. 676. The constant part and the residual c. -/
@[expose] public section
noncomputable section
open Finset Function FiniteLottery
namespace Gibbard1977
variable {m n : ℕ} {d : Mechanism m n} {i : Fin m} {A B : Rank n} {x y : Fin n}

def allLast (P : Reports m n) (z : Fin n) : Reports m n := fun i => bottom (P i) z

def base (d : Mechanism m n) : Mechanism m n := fun _ z =>
  d (allLast (fun _ => Equiv.refl _) z) z

def residual (d : Mechanism m n) : Mechanism m n := fun P z =>
  d P z - base d P z - ∑ i, unilateralPart d i P z

structure Good (d : Mechanism m n) : Prop where
  pos : ∀ P z, 0 ≤ d P z
  loc : AllVoters Localized d
  np : AllVoters Nonperverse d

theorem base_good (hd : Decision d) : Good (base d) :=
  ⟨fun _ _ => (hd _).1 _,fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ => le_rfl⟩

theorem part_good (hd : Good d) (i : Fin m) : Good (unilateralPart d i) := by
  obtain ⟨hp,_,_,hl,hn⟩ := lemma4ii hd.loc hd.np i
  exact ⟨hp,hl,hn⟩

theorem residual_local (hd : Good d) : AllVoters Localized (residual d) := by
  intro P i R S Z hR hS
  have h := hd.loc P i R S Z hR hS
  have hu (j) := (part_good hd j).loc P i R S Z hR hS
  unfold slice at *
  unfold residual
  simp only [sum_sub_distrib,h]
  rw [sum_comm (s := Z) (t := univ),sum_comm (s := Z) (t := univ)]
  simp_rw [hu]
  rfl

theorem residual_delta (P : Reports m n) (i : Fin m) (A B : Rank n) (y : Fin n) :
    delta (residual d) P i A B y =
      delta d P i A B y - (part d i B y - part d i A y) := by
  have hs (R : Rank n) :
      ∑ j, unilateralPart d j (update P i R) y =
      part d i R y + ∑ j ∈ univ.erase i, unilateralPart d j P y := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [unilateralPart,update_self]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
  unfold delta slice residual
  rw [hs,hs]
  unfold base
  ring

theorem residual_np (hd : Good d) : AllVoters Nonperverse (residual d) := by
  intro P i A B x y sw
  apply sub_nonneg.mp
  change 0 ≤ delta (residual d) P i A B y
  rw [residual_delta,lemma4i hd.loc i sw]
  exact sub_nonneg.mpr (inf'_le _ (mem_univ P))

theorem base_eq (hl : AllVoters Localized d) (P Q : Reports m n) (z : Fin n) :
    d (allLast P z) z = d (allLast Q z) z := by
  apply replace_reports (allLast P z) (allLast Q z) (fun R => d (allLast P z) z = d R z) rfl
  intro R i hi ih
  refine ih.trans ?_
  have h := same_last (hl R i) (P i) (Q i) z
  change R i = bottom (P i) z at hi
  unfold slice at h
  rwa [← hi,update_eq_self] at h

theorem part_last (hl : AllVoters Localized d) (i : Fin m) (P : Rank n) (z : Fin n) :
    part d i (bottom P z) z = 0 := by
  obtain ⟨Q,_,he⟩ := exists_mem_eq_inf' univ_nonempty (gain d i (bottom P z) z)
  unfold part
  rw [he,gain,same_last (hl Q i) P (bottom P z) z,sub_self]

theorem residual_last (hl : AllVoters Localized d) (P : Reports m n) (z : Fin n) :
    residual d (allLast P z) z = 0 := by
  rw [residual,base, base_eq hl P (fun _ => Equiv.refl _) z, sub_self]
  simp [unilateralPart,allLast,part_last hl]

theorem residual_good (hd : Good d) : Good (residual d) := by
  have hl := residual_local hd
  have hn := residual_np hd
  refine ⟨fun P z => ?_,hl,hn⟩
  apply replace_reports (allLast P z) P (fun R => 0 ≤ residual d R z)
    (residual_last hd.loc P z).ge
  intro R i hi ih
  have h := last_le (hl R i) (hn R i) (P i) z
  change R i = bottom (P i) z at hi
  unfold slice at h
  rw [← hi,update_eq_self] at h
  exact ih.trans h

/-- Definition 10. Even the switching voter's other comparisons can now vary. -/
def Ignores (c : Mechanism m n) : Prop :=
  ∀ (i : Fin m) (x y : Fin n) (P Q : Reports m n) (A B R S : Rank n),
    Switch A B x y → Switch R S x y →
    (∀ j, j ≠ i → (P j x < P j y ↔ Q j x < Q j y)) →
    delta c P i A B y = delta c Q i R S y

/-- Lemma 5. Subtraction removes the own-ranking summand from Lemma 3. -/
theorem residual_ignores (hd : Good d) : Ignores (residual d) := by
  intro i x y P Q A B R S sw sw' he
  rw [pairwise_isolated (residual_local hd) sw he,residual_delta,residual_delta,
    lemma4i hd.loc i sw,lemma4i hd.loc i sw']
  obtain ⟨γ,δ,h⟩ := decomposable hd.loc i x y sw.ne
  obtain ⟨U,_,hu⟩ := exists_mem_eq_inf' univ_nonempty (fun T => delta d T i A B y)
  obtain ⟨V,_,hv⟩ := exists_mem_eq_inf' univ_nonempty (fun T => delta d T i R S y)
  have h₁ := hu.ge.trans (inf'_le (fun T => delta d T i A B y) (mem_univ V))
  have h₂ := hv.ge.trans (inf'_le (fun T => delta d T i R S y) (mem_univ U))
  rw [hu,hv]
  linarith [h U _ _ sw,h V _ _ sw,h Q _ _ sw,h U _ _ sw',h V _ _ sw',h Q _ _ sw']
end Gibbard1977
