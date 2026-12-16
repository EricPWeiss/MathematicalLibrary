module

public import MathematicalLibrary.Papers.Gibbard1977.Strategyproof

/-! Gibbard (1977), §4. Lift the switch proofs to arbitrary finite electorates.
A slice varies just one voter's ballot. The weight in a scheme is constant
over all profiles. A decision scheme has weight one. -/
@[expose] public section
open Finset FiniteLottery Function
namespace Gibbard1977
variable {m n : ℕ}
abbrev Reports (m n : ℕ) := Fin m → Rank n
abbrev Mechanism (m n : ℕ) := Reports m n → Fin n → ℝ

def slice (d : Mechanism m n) (P : Reports m n) (i : Fin m) : Slice n :=
  fun R => d (update P i R)

def AllVoters (A : Slice n → Prop) (d : Mechanism m n) : Prop :=
  ∀ P i, A (slice d P i)

def Scheme (d : Mechanism m n) : Prop :=
  ∀ P Q, ∑ a, d P a = ∑ a, d Q a

def Decision (d : Mechanism m n) : Prop := ∀ P, d P ∈ simplex _

/-- One report at a time. The invariant needs to hold at each intermediate profile. -/
theorem replace_reports (P Q : Reports m n) (H : Reports m n → Prop) (hP : H P)
    (step : ∀ R i, R i = P i → H R → H (update R i (Q i))) : H Q := by
  let mix (T : Finset (Fin m)) : Reports m n := fun j => if j ∈ T then Q j else P j
  have h (T : Finset (Fin m)) : H (mix T) := by
    induction T using Finset.induction_on with
    | empty => simpa [mix] using hP
    | @insert i T hi ih =>
      have e : mix (insert i T) = update (mix T) i (Q i) := by
        funext j
        by_cases hji : j = i
        · simp [hji,mix]
        · simp [mix,hji,update_of_ne]
      rw [e]
      exact step _ _ (by simp [mix,hi]) ih
  simpa [mix] using h univ

theorem scheme_of_localized {d : Mechanism m n} (hl : AllVoters Localized d) :
    Scheme d := by
  intro P Q
  apply replace_reports P Q (fun R => ∑ a, d P a = ∑ a, d R a) rfl
  intro R i _ he
  refine he.trans ?_
  simpa only [slice, update_eq_self] using weight_of_localized (hl R i) (R i) (Q i)

/-- Lemma 1 for the entire profile. The algebra does not require nonnegative weights. -/
theorem lemma1_profiles (d : Mechanism m n) :
    (AllVoters Localized d ↔ Scheme d ∧ AllVoters Responsive d) ∧
    (AllVoters Localized d ↔ AllVoters Responsive d ∧ AllVoters PairMass d) := by
  constructor
  · refine ⟨fun h => ⟨scheme_of_localized h,fun P i => responsive_of_localized (h P i)⟩,?_⟩
    rintro ⟨hw,hr⟩ P i
    exact (lemma1 _).1.mpr ⟨fun _ _ => hw _ _,hr P i⟩
  · exact ⟨fun h => ⟨fun P i => ((lemma1 _).2.mp (h P i)).1,
      fun P i => ((lemma1 _).2.mp (h P i)).2⟩,
      fun ⟨hr,hp⟩ P i => (lemma1 _).2.mpr ⟨hr P i,hp P i⟩⟩

def Truthful (d : Mechanism m n) : Prop :=
  ∀ P i Q u, Fits (P i) u → EU u (d (update P i Q)) ≤ EU u (d P)

theorem truthful_iff (d : Mechanism m n) : Truthful d ↔ AllVoters Strategyproof d := by
  constructor
  · intro h P i R Q u hu
    have t := h (update P i R) i Q u (by rwa [update_self])
    simpa only [slice,update_idem] using t
  · intro h P i Q u hu
    simpa only [slice,update_eq_self] using h P i (P i) Q u hu

theorem lemma2_profiles {d : Mechanism m n} (hd : Decision d) :
    Truthful d ↔ AllVoters Localized d ∧ AllVoters Nonperverse d := by
  rw [truthful_iff]
  have hs (P i) : Strategyproof (slice d P i) ↔
      Localized (slice d P i) ∧ Nonperverse (slice d P i) := lemma2 fun _ => hd _
  exact ⟨fun h => ⟨fun P i => ((hs P i).mp (h P i)).1,fun P i => ((hs P i).mp (h P i)).2⟩,
    fun ⟨hl,hn⟩ P i => (hs P i).mpr ⟨hl P i,hn P i⟩⟩

def mix {I : Type} [Fintype I] (w : I → ℝ) (d : I → Mechanism m n) : Mechanism m n :=
  fun P a => ∑ i, w i * d i P a

/-- The sufficiency direction on p. 677. Locality and nonperversity pass to
the mixture. Apply Lemma 2. No range restriction on the components is needed here. -/
theorem truthful_mixture {I : Type} [Fintype I] (d : I → Mechanism m n)
    (w : I → ℝ) (hw : w ∈ simplex I) (hd : ∀ i, Decision (d i))
    (hl : ∀ i, AllVoters Localized (d i)) (hn : ∀ i, AllVoters Nonperverse (d i)) :
    Truthful (mix w d) := by
  have hm : Decision (mix w d) := by
    intro P
    refine ⟨fun a => sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hd i P).1 a),?_⟩
    unfold mix
    rw [sum_comm]
    simp only [← mul_sum, fun i => (hd i P).2, mul_one, hw.2]
  apply (lemma2_profiles hm).mpr
  constructor
  · intro P k R S Z hR hS
    unfold slice mix
    rw [sum_comm,sum_comm (s := Z)]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,← mul_sum]
    exact congrArg (w i * ·) (hl i P k R S Z hR hS)
  · intro P k R S x y sw
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hn i P k R S x y sw) (hw.1 i)
end Gibbard1977
