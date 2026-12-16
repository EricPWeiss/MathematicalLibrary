module

public import MathematicalLibrary.Papers.Gibbard1977.RandomDictatorship

/-! Gibbard (1977), §5, Definition 13 and Corollary 2, pp. 678–679.
The Pareto test is strict for *every* voter. Utility scales may be chosen
independently subject to fitting the reported rankings. -/
@[expose] public section
noncomputable section
open Finset FiniteLottery
namespace Gibbard1977
variable {m n : ℕ} {d : Mechanism m n}

def ExAnte (d : Mechanism m n) : Prop :=
  ∀ P (u : Fin m → Fin n → ℝ), (∀ i, Fits (P i) (u i)) →
    ∀ q ∈ simplex (Fin n), ¬ (∀ i, EU (u i) (d P) < EU (u i) q)

theorem eu_point (u : Fin n → ℝ) (a : Fin n) : EU u (point a) = u a := by
  simp [EU, point]

/-- Move the entire probability of a dominated alternative y to its dominator x. -/
theorem exPost_of_exAnte (hd : Decision d) (he : ExAnte d) : ExPost d := by
  intro P x y h
  by_contra hne
  have hy := lt_of_le_of_ne ((hd P).1 y) (Ne.symm hne)
  let u (i : Fin m) (a : Fin n) := -((P i a).val : ℝ)
  have hu (i) : Fits (P i) (u i) := by
    intro a b
    simp only [u, neg_lt_neg_iff, Nat.cast_lt, Fin.lt_def]
  let q (a) := d P a - d P y * point y a + d P y * point x a
  have hq : q ∈ simplex (Fin n) := by
    constructor
    · intro a
      apply add_nonneg _ (mul_nonneg hy.le ((point_mem x).1 a))
      by_cases ha : a = y
      · simp [point,ha]
      · simpa [point,ha] using (hd P).1 a
    · unfold q
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
        (point_mem x).2,(point_mem y).2,(hd P).2]
      ring
  apply he P u hu q hq
  intro i
  have diff : EU (u i) q = EU (u i) (d P) - d P y * EU (u i) (point y) +
      d P y * EU (u i) (point x) := by
    unfold EU
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    unfold q
    ring
  rw [diff, eu_point, eu_point]
  linarith [mul_lt_mul_of_pos_left ((hu i x y).mp (h i)) hy]

theorem dictator_point (hd : Decision d) {i : Fin m} (hi : Dictator d i)
    (P : Reports m n) (o : Fin n) (ho : o.val = 0) :
    d P = point ((P i).symm o) := by
  let a := (P i).symm o
  have ht : P i a = o := (P i).apply_symm_apply o
  have hz (z : Fin n) (hne : z ≠ a) : d P z = 0 := by
    have := (P i).injective.ne hne
    exact hi P a z (by omega)
  have ha := (hd P).2
  rw [sum_eq_single a (fun z _ hn => hz z hn) (by simp)] at ha
  funext z
  change d P z = point a z
  by_cases h : z = a
  · simp [point,h,ha]
  · simp [point,h,hz z h]

/-- Combine the weights of components controlled by the same voter. -/
theorem voter_weights (hr : RandomDictatorship d) (o : Fin n) (ho : o.val = 0) :
    ∃ w ∈ simplex (Fin m), ∀ P u, EU u (d P) = ∑ i, w i * u ((P i).symm o) := by
  obtain ⟨I,fi,a,b,ha,_,hb,hc,rfl⟩ := hr
  choose c h using hc
  let w (i : Fin m) := ∑ j, if c j = i then a j else 0
  refine ⟨w,⟨fun _ => sum_nonneg fun j _ => by split <;> simp [ha.1 j],?_⟩,?_⟩
  · unfold w
    rw [sum_comm]
    simpa using ha.2
  · intro P u
    calc
      _ = ∑ j, a j * EU u (b j P) := by
        unfold mix EU
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun z _ => mul_left_comm _ _ _
      _ = ∑ j, a j * u ((P (c j)).symm o) := by
        apply sum_congr rfl
        intro j _
        rw [dictator_point (hb j) (h j) P o ho, eu_point]
      _ = _ := by
        unfold w
        simp_rw [sum_mul]
        rw [sum_comm (s := (univ : Finset (Fin m)))]
        simp [ite_mul]

/-- The second-ranked option is worth strictly between the given weight and 1. -/
private def score (a : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 1 else if r = 1 then (1 + a) / 2 else 2 - (r : ℝ)

private theorem score_anti {a : ℝ} (ha : 0 < a) (hb : a < 1) : StrictAnti (score a) := by
  apply strictAnti_nat_of_succ_lt
  rintro (_|_|r)
  · norm_num [score]; linarith
  · norm_num [score]; linarith
  · simp [score]

/-- Voter k leads with x, the rest with z. All rank y second. The degenerate
lottery on y improves the expected utility of every voter. -/
private theorem compromise (hn : 3 ≤ n) (w : Fin m → ℝ) (hw : w ∈ simplex _)
    (k : Fin m) (hk : 0 < w k) (hk' : w k < 1)
    (rep : ∀ P u, EU u (d P) = ∑ i, w i * u ((P i).symm ⟨0, by omega⟩)) :
    ¬ ExAnte d := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  let z : Fin n := ⟨2, by omega⟩
  have hyx : y ≠ x := by simp [x,y]
  have hyz : y ≠ z := by simp [y,z]
  let P : Reports m n := fun i => if i = k then Equiv.refl _ else Equiv.swap x z
  let a (i) := if i = k then w k else 1 - w k
  let u (i : Fin m) (b : Fin n) := score (a i) (P i b).val
  have bounds (i) : 0 < a i ∧ a i < 1 := by unfold a; split <;> constructor <;> linarith
  have fits (i) : Fits (P i) (u i) := by
    intro b c
    exact (score_anti (bounds i).1 (bounds i).2).lt_iff_gt.symm
  have top (j) : (P j).symm x = if j = k then x else z := by
    by_cases hj : j = k
    · simp [P,hj]
    · simp [P,hj]
  have value (i) : EU (u i) (d P) = a i := by
    rw [rep]
    change ∑ j, w j * u i ((P j).symm x) = a i
    simp_rw [top]
    by_cases hi : i = k
    · rw [sum_eq_single_of_mem k (mem_univ k)]
      · simp [u,P,a,hi,score,x]
      · intro j _ hj
        simp [u,P,hi,hj,score,z]
    · rw [← add_sum_erase _ _ (mem_univ k)]
      have hs : ∑ j ∈ univ.erase k, w j * u i (if j = k then x else z) =
          ∑ j ∈ univ.erase k, w j := by
        apply sum_congr rfl
        intro j hj
        simp only [ite_eq_right (mem_erase.mp hj).1,u,P,ite_eq_right hi,Equiv.swap_apply_right]
        simp [score,x]
      rw [hs]
      have hw' := (add_sum_erase _ w (mem_univ k)).trans hw.2
      simp only [ite_true,u,P,ite_eq_right hi,Equiv.swap_apply_left,a]
      norm_num [score,z]
      linarith [hw.2]
  intro he
  apply he P u fits (point y) (point_mem y)
  intro i
  have hy : P i y = y := by
    unfold P
    split
    · rfl
    · exact Equiv.swap_apply_of_ne_of_ne hyx hyz
  rw [value, eu_point]
  unfold u
  rw [hy]
  change a i < score (a i) 1
  norm_num [score]
  linarith [(bounds i).2]

/-- Ex ante Pareto optimality removes all randomization over distinct dictators. -/
theorem corollary2 (hm : 0 < m) (hn : 3 ≤ n) (hd : Decision d)
    (ht : Truthful d) (he : ExAnte d) : Dictatorial d := by
  have hr := corollary1 hm hn hd ht (exPost_of_exAnte hd he)
  let o : Fin n := ⟨0,by omega⟩
  obtain ⟨w,hw,rep⟩ := voter_weights hr o rfl
  obtain ⟨k,hk⟩ : ∃ k, 0 < w k := by
    by_contra! h
    have hle := sum_nonpos (s := univ) (fun j _ => h j)
    linarith [hw.2]
  have h1 : w k = 1 := by
    apply le_antisymm ((single_le_sum (fun i _ => hw.1 i) (mem_univ k)).trans hw.2.le)
    exact le_of_not_gt fun hl => compromise hn w hw k hk hl rep he
  have hz : ∑ i ∈ univ.erase k, w i = 0 := by
    linarith [(add_sum_erase _ w (mem_univ k)).trans hw.2]
  refine ⟨k,?_⟩
  intro P x y hxy
  have hnz : (P k).symm o ≠ y := by
    intro e
    have ht' := (P k).apply_symm_apply o
    rw [e] at ht'
    have ho : o.val = 0 := rfl
    omega
  have e := rep P (point y)
  rw [sum_eq_single_of_mem k (mem_univ k)] at e
  · simpa [EU,point,hnz] using e
  · intro i hi hne
    have hi0 := (sum_eq_zero_iff_of_nonneg (fun j _ => hw.1 j)).mp hz i
      (mem_erase.mpr ⟨hne,hi⟩)
    rw [hi0,zero_mul]

end Gibbard1977
