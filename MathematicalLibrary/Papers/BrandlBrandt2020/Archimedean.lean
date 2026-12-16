module

public import MathematicalLibrary.Papers.FiniteLottery

/-! Brandl and Brandt (2020), *Arrovian Aggregation of Convex Preferences*,
Appendix, Lemma 1 (pp. 32–33). Strict contours are open in the simplex.
A relation on the ambient space is only tested on lotteries. -/
@[expose] public section
noncomputable section
open Set Topology FiniteLottery
namespace BrandlBrandt2020
variable {X : Type} [Fintype X]

def mixture (p r : X → ℝ) (t : ℝ) := t • p + (1 - t) • r

/-- Relative openness, expressed with ambient neighborhoods. -/
def OpenContours (R : (X → ℝ) → (X → ℝ) → Prop) : Prop :=
  ∀ q ∈ simplex X, ∀ p ∈ simplex X,
    (R q p → {x | R q x} ∈ 𝓝[simplex X] p) ∧
    (R p q → {x | R x q} ∈ 𝓝[simplex X] p)

theorem lemma1 (R : (X → ℝ) → (X → ℝ) → Prop)
    (ha : ∀ x ∈ simplex X, ∀ y ∈ simplex X, R x y → ¬R y x)
    (ho : OpenContours R) {p q r : X → ℝ} (hp : p ∈ simplex X) (hq : q ∈ simplex X)
    (hr : r ∈ simplex X) (hpq : R p q) (hqr : R q r) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ¬R q (mixture p r t) ∧ ¬R (mixture p r t) q := by
  let f := mixture p r
  let L := {t ∈ Icc (0 : ℝ) 1 | R q (f t)}
  have f0 : f 0 = r := by simp [f,mixture]
  have f1 : f 1 = p := by simp [f,mixture]
  have fm : MapsTo f (Icc 0 1) (simplex X) :=
    fun _ ht => convex X hp hr ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have fc : Continuous f :=
    (continuous_id.smul continuous_const).add ((continuous_const.sub continuous_id).smul
      continuous_const)
  have h0 : (0 : ℝ) ∈ L := ⟨⟨le_rfl,zero_le_one⟩,by rwa [f0]⟩
  have hne : L.Nonempty := ⟨0,h0⟩
  have hb : (1 : ℝ) ∈ upperBounds L := fun _ ht => ht.1.2
  let t := sSup L
  have lub : IsLUB L t := isLUB_csSup hne ⟨1,hb⟩
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨lub.1 h0,lub.2 hb⟩
  have pull {V : Set (X → ℝ)} (hv : V ∈ 𝓝[simplex X] (f t)) :
      ∃ U ∈ 𝓝 t, U ∩ Icc 0 1 ⊆ f ⁻¹' V := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    exact (fc.continuousWithinAt.tendsto_nhdsWithin fm) hv
  -- A lower-contour point at the supremum would extend L to the right.
  have hL : ¬R q (f t) := by
    intro h
    have ht1 : t < 1 := ht.2.lt_of_ne fun he => ha p hp q hq hpq (by rwa [he,f1] at h)
    obtain ⟨U,hU,hu⟩ := pull ((ho q hq _ (fm ht)).1 h)
    obtain ⟨l,u,htu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨z,hz,hzu⟩ := exists_between (lt_min htu.2 ht1)
    have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hz.le, (lt_min_iff.mp hzu).2.le⟩
    have hzU : z ∈ U := hsub ⟨htu.1.trans hz,(lt_min_iff.mp hzu).1⟩
    exact hz.not_ge (lub.1 (show z ∈ L from ⟨hz',hu ⟨hzU,hz'⟩⟩))
  -- An upper-contour neighborhood must meet L by the supremum property.
  have hU : ¬R (f t) q := by
    intro h
    obtain ⟨U,hU,hu⟩ := pull ((ho q hq _ (fm ht)).2 h)
    obtain ⟨z,hz,hzL⟩ := mem_closure_iff_nhds.mp (lub.mem_closure hne) U hU
    exact ha q hq _ (fm hzL.1) hzL.2 (hu ⟨hz,hzL.1⟩)
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,hL,hU⟩
  · intro he
    exact hL (by rwa [← he,f0])
  · intro he
    exact hU (by rwa [he,f1])
end BrandlBrandt2020
