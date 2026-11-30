import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.MultiModelMassLemmas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue

/-!
# BBS2026 — REP-LEM02, step 2: Realization by monotone task partitions

Source: arXiv:2502.07736v2, Appendix A, pp. 36–37, proof of
Lemma 2. The paper asserts that the optimal model-specific moments
determine a monotone partition of the continuum of tasks.

We use the existing Lebesgue task measure restricted to [0,1].
The cumulative integral of the nonnegative transformed valuation
is continuous, so every desired partial mass can be realized by a
cutpoint. Induction constructs the ordered intervals and proves
that they partition the task space (up to the null endpoint 0).
We also prove mass conservation for all measurable partitions,
not just interval partitions.

No additional economic or atomlessness hypothesis. The integrability
and measurability assumptions are those already used in Proposition 2.
This module works with equation (18) as the reduced partition payoff;
the separate connection of (18) to masked buyer types is in the
subsequent replication step.
-/

open MeasureTheory
open scoped BigOperators

namespace BBS2026
namespace Lemma2Replication
noncomputable section

/-- REP-LEM02-D05: A measurable partition of an interval, using
half-open intervals to avoid double counting cutpoints. -/
structure IsTaskPartition {L : ℕ} (u v : ℝ) (I : Fin L → Set ℝ) : Prop where
  measurable : ∀ l, MeasurableSet (I l)
  disjoint : Pairwise (Function.onFun Disjoint I)
  cover : (⋃ l, I l) = Set.Ioc u v

/-- REP-LEM02-D06: Ordering of tasks across the model indices.
Each earlier model is assigned only earlier tasks. -/
def IsOrderedPartition {L : ℕ} (I : Fin L → Set ℝ) : Prop :=
  ∀ l m, l < m → ∀ x ∈ I l, ∀ y ∈ I m, x < y

/-- REP-LEM02-D07: The transformed valuation mass on model l's tasks. -/
def partitionMass (w : BuyerType) (σ : ℝ) (I : Set ℝ) : ℝ :=
  ∫ i in I, taskValue w i ^ aggregationExponent σ ∂taskMeasure

/-- REP-LEM02-D08: Total optimized payoff conditional on a task split,
using the expression (18) from the paper. -/
def partitionPayoff {L : ℕ} (w : BuyerType) (σ : ℝ)
    (Q : Fin L → ℝ) (I : Fin L → Set ℝ) : ℝ :=
  massPayoff σ Q (fun l => partitionMass w σ (I l))

/-- REP-LEM02-D09: Attainable partition payoffs in (19). -/
def attainablePartitionPayoffs {L : ℕ} (w : BuyerType) (σ : ℝ)
    (Q : Fin L → ℝ) : Set ℝ :=
  {p | ∃ I : Fin L → Set ℝ, IsTaskPartition 0 1 I ∧
    partitionPayoff w σ Q I = p}

/-- REP-LEM02-D10: Buyer's optimized payoff over task-model partitions. -/
def multiModelPayoff {L : ℕ} (w : BuyerType) (σ : ℝ) (Q : Fin L → ℝ) : ℝ :=
  sSup (attainablePartitionPayoffs w σ Q)

private theorem ordered_disjoint {L : ℕ} (I : Fin L → Set ℝ)
    (hI : IsOrderedPartition I) : Pairwise (Function.onFun Disjoint I) := by
  intro l m hne
  change Disjoint (I l) (I m)
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (lt_irrefl x) (hI l m hlt x hx x hy)
  · exact (lt_irrefl x) (hI m l hgt x hy x hx)

/-- REP-LEM02-P01: A continuous cumulative integral realizes any mass
between zero and the total mass on the interval. -/
theorem exists_taskCut (f : ℝ → ℝ) (hf : Integrable f taskMeasure)
    (hn : ∀ i, 0 ≤ f i) (u v a : ℝ) (huv : u ≤ v)
    (ha : 0 ≤ a) (hmax : a ≤ ∫ i in u..v, f i ∂taskMeasure) :
    ∃ t ∈ Set.Icc u v, (∫ i in u..t, f i ∂taskMeasure) = a := by
  letI : NullSingletonClass taskMeasure := by
    unfold taskMeasure
    infer_instance
  let F : ℝ → ℝ := fun t => ∫ i in u..t, f i ∂taskMeasure
  have hc : Continuous F := hf.continuous_primitive u
  have h0 : F u = 0 := by simp [F]
  have hmem : a ∈ Set.Icc (F u) (F v) := ⟨by rw [h0]; exact ha, hmax⟩
  exact intermediate_value_Icc huv hc.continuousOn hmem

/-- REP-LEM02-P02: Any finite list of nonnegative target masses summing
to the interval's total has an ordered interval realization.
This proves the partition existence step implicit after (42). -/
theorem exists_orderedTaskPartition
    (f : ℝ → ℝ) (hf : Integrable f taskMeasure) (hn : ∀ i, 0 ≤ f i)
    (n : ℕ) :
    ∀ (u v : ℝ) (a : Fin (n + 1) → ℝ), u ≤ v →
      (∀ l, 0 ≤ a l) →
      (∑ l, a l) = (∫ i in u..v, f i ∂taskMeasure) →
      ∃ I : Fin (n + 1) → Set ℝ,
        IsTaskPartition u v I ∧ IsOrderedPartition I ∧
        (∀ l, ∃ s t : ℝ, s ≤ t ∧ I l = Set.Ioc s t) ∧
        (∀ l, (∫ i in I l, f i ∂taskMeasure) = a l) := by
  classical
  induction n with
  | zero =>
    intro u v a huv ha hsum
    let I : Fin 1 → Set ℝ := fun _ => Set.Ioc u v
    have hord : IsOrderedPartition I := by
      intro l m hlt
      have heq : l = m := Subsingleton.elim _ _
      exact (hlt.ne heq).elim
    refine ⟨I, ⟨fun _ => measurableSet_Ioc, ordered_disjoint I hord, ?_⟩,
      hord, fun _ => ⟨u, v, huv, rfl⟩, ?_⟩
    · ext x
      simp [I]
    · intro l
      have hl : l = 0 := by
        apply Fin.ext
        omega
      subst l
      change (∑ k : Fin 1, a k) = (∫ i in u..v, f i ∂taskMeasure) at hsum
      rw [Fin.sum_univ_one, intervalIntegral.integral_of_le huv] at hsum
      exact hsum.symm
  | succ n ih =>
    intro u v a huv ha hsum
    have hsplit : a 0 + (∑ l : Fin (n + 1), a l.succ) =
        (∫ i in u..v, f i ∂taskMeasure) := by
      simpa only [Fin.sum_univ_succ] using hsum
    have htail : 0 ≤ ∑ l : Fin (n + 1), a l.succ :=
      Finset.sum_nonneg (fun l _ => ha l.succ)
    have hmax : a 0 ≤ ∫ i in u..v, f i ∂taskMeasure := by linarith
    obtain ⟨t, ht, htMass⟩ := exists_taskCut f hf hn u v (a 0) huv (ha 0) hmax
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (a := u) (b := t))
      (hf.intervalIntegrable (a := t) (b := v))
    have htailSum : (∑ l : Fin (n + 1), a l.succ) =
        (∫ i in t..v, f i ∂taskMeasure) := by linarith
    obtain ⟨J, hJ, hJord, hJinterval, hJmass⟩ :=
      ih t v (fun l => a l.succ) ht.2 (fun l => ha l.succ) htailSum
    let I : Fin (n + 2) → Set ℝ := Fin.cases (Set.Ioc u t) J
    have hsub (l : Fin (n + 1)) : J l ⊆ Set.Ioc t v := by
      intro x hx
      have hx' : x ∈ ⋃ m, J m := Set.mem_iUnion.mpr ⟨l, hx⟩
      rw [hJ.cover] at hx'
      exact hx'
    have hmeas : ∀ l, MeasurableSet (I l) := by
      intro l
      rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨j, rfl⟩
      · simpa only [I, Fin.cases_zero] using
          (measurableSet_Ioc : MeasurableSet (Set.Ioc u t))
      · simpa only [I, Fin.cases_succ] using hJ.measurable j
    have hord : IsOrderedPartition I := by
      intro l m hlm x hx y hy
      rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
        · exact (lt_irrefl _ hlm).elim
        · simp only [I, Fin.cases_zero] at hx
          simp only [I, Fin.cases_succ] at hy
          exact lt_of_le_of_lt hx.2 (hsub m' hy).1
      · rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m', rfl⟩
        · exact (Fin.not_lt_zero _ hlm).elim
        · simp only [I, Fin.cases_succ] at hx hy
          exact hJord l' m' (Fin.succ_lt_succ_iff.mp hlm) x hx y hy
    refine ⟨I, ⟨hmeas, ordered_disjoint I hord, ?_⟩, hord, ?_, ?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hx
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨j, rfl⟩
        · simp only [I, Fin.cases_zero] at hl
          exact ⟨hl.1, hl.2.trans ht.2⟩
        · simp only [I, Fin.cases_succ] at hl
          have hx' := hsub j hl
          exact ⟨lt_of_le_of_lt ht.1 hx'.1, hx'.2⟩
      · intro hx
        by_cases hxt : x ≤ t
        · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
          simpa only [I, Fin.cases_zero] using
            (show x ∈ Set.Ioc u t from ⟨hx.1, hxt⟩)
        · have hx' : x ∈ ⋃ j, J j := by
            rw [hJ.cover]
            exact ⟨lt_of_not_ge hxt, hx.2⟩
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
          refine Set.mem_iUnion.mpr ⟨j.succ, ?_⟩
          simpa only [I, Fin.cases_succ] using hj
    · intro l
      rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨j, rfl⟩
      · exact ⟨u, t, ht.1, by simp only [I, Fin.cases_zero]⟩
      · simpa only [I, Fin.cases_succ] using hJinterval j
    · intro l
      rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨j, rfl⟩
      · simpa only [I, Fin.cases_zero, intervalIntegral.integral_of_le ht.1]
          using htMass
      · simpa only [I, Fin.cases_succ] using hJmass j

/-- REP-LEM02-P03: The unit interval's cumulative mass equals the
existing aggregate type moment. The endpoint 0 is null. -/
theorem typeMoment_eq_interval (w : BuyerType) (σ : ℝ) :
    typeMoment w σ =
      (∫ i in (0 : ℝ)..1, taskValue w i ^ aggregationExponent σ ∂taskMeasure) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  unfold typeMoment taskMeasure
  change (∫ i in Set.Icc (0 : ℝ) 1, taskValue w i ^ aggregationExponent σ) =
    (∫ i, taskValue w i ^ aggregationExponent σ ∂
      (volume.restrict (Set.Icc (0 : ℝ) 1)).restrict (Set.Ioc (0 : ℝ) 1))
  have hs : Set.Ioc (0 : ℝ) 1 ⊆ Set.Icc 0 1 := fun _ h => ⟨h.1.le, h.2⟩
  rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hs]
  exact integral_Icc_eq_integral_Ioc

/-- REP-LEM02-P04: Mass on any measurable task subset is nonnegative. -/
theorem partitionMass_nonneg (w : BuyerType) (σ : ℝ) (I : Set ℝ) :
    0 ≤ partitionMass w σ I := by
  unfold partitionMass
  exact integral_nonneg (fun i => Real.rpow_nonneg (taskValue_nonneg w i) _)

/-- REP-LEM02-P05: Conservation of mass for every measurable partition. -/
theorem partitionMass_sum {L : ℕ} (w : BuyerType) (σ : ℝ)
    (hσ : ValidSigma σ) (hw : MeasurableBuyer w)
    (I : Fin L → Set ℝ) (hI : IsTaskPartition 0 1 I) :
    (∑ l, partitionMass w σ (I l)) = typeMoment w σ := by
  have hf := transformedType_integrable w σ hσ hw
  have h := integral_iUnion hI.measurable hI.disjoint hf.integrableOn
  rw [tsum_fintype, hI.cover] at h
  unfold partitionMass
  rw [typeMoment_eq_interval w σ, intervalIntegral.integral_of_le zero_le_one]
  exact h.symm

/-- REP-LEM02-P06: Realize the authors' target masses on the original
task continuum, not a discrete relaxation. -/
theorem exists_partition_of_masses {L : ℕ} (w : BuyerType) (σ : ℝ)
    (hσ : ValidSigma σ) (hw : MeasurableBuyer w) (hL : 0 < L)
    (a : Fin L → ℝ) (ha : ∀ l, 0 ≤ a l)
    (hsum : (∑ l, a l) = typeMoment w σ) :
    ∃ I : Fin L → Set ℝ, IsTaskPartition 0 1 I ∧ IsOrderedPartition I ∧
      (∀ l, ∃ s t : ℝ, s ≤ t ∧ I l = Set.Ioc s t) ∧
      ∀ l, partitionMass w σ (I l) = a l := by
  cases L with
  | zero => omega
  | succ n =>
    exact exists_orderedTaskPartition
      (fun i => taskValue w i ^ aggregationExponent σ)
      (transformedType_integrable w σ hσ hw)
      (transformedType_nonneg w σ) n 0 1 a zero_le_one ha
      (hsum.trans (typeMoment_eq_interval w σ))

/-- REP-LEM02-P07: The authors' positive-type, positive-quality case.
The maximum is attained by a monotone partition of the continuum.
This is the positive case of Lemma 2 after equation (18). -/
theorem lemma2_positive {L : ℕ} (w : BuyerType) (σ : ℝ)
    (hσ : ValidSigma σ) (hw : MeasurableBuyer w) (hL : 0 < L)
    (Q : Fin L → ℝ) (hQ : ∀ l, 0 < Q l)
    (hM : 0 < typeMoment w σ) :
    IsGreatest (attainablePartitionPayoffs w σ Q)
      (aggregateType w σ * qualityMoment σ Q ^ σ) := by
  let M := typeMoment w σ
  let a := optimalTaskMass σ M Q
  obtain ⟨I, hI, _, _, hmass⟩ := exists_partition_of_masses w σ hσ hw hL a
    (fun l => (optimalTaskMass_pos σ M Q hL hM hQ l).le)
    (optimalTaskMass_sum σ M Q hL hQ)
  have heq : (fun l => partitionMass w σ (I l)) = a := funext hmass
  constructor
  · refine ⟨I, hI, ?_⟩
    unfold partitionPayoff
    rw [heq]
    exact optimalTaskMass_payoff σ M Q hσ hL hM hQ
  · intro p hp
    obtain ⟨J, hJ, rfl⟩ := hp
    unfold partitionPayoff
    calc
      massPayoff σ Q (fun l => partitionMass w σ (J l)) ≤ massPayoff σ Q a :=
        optimalTaskMass_maximizes σ M Q _ hσ hL hM hQ
          (fun l => partitionMass_nonneg w σ (J l))
          (partitionMass_sum w σ hσ hw J hJ)
      _ = _ := optimalTaskMass_payoff σ M Q hσ hL hM hQ

end
end Lemma2Replication
end BBS2026

#print axioms BBS2026.Lemma2Replication.exists_taskCut
#print axioms BBS2026.Lemma2Replication.exists_orderedTaskPartition
#print axioms BBS2026.Lemma2Replication.typeMoment_eq_interval
#print axioms BBS2026.Lemma2Replication.partitionMass_nonneg
#print axioms BBS2026.Lemma2Replication.partitionMass_sum
#print axioms BBS2026.Lemma2Replication.exists_partition_of_masses
#print axioms BBS2026.Lemma2Replication.lemma2_positive
