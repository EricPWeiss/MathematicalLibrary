import MathematicalLibrary.Papers.ChadeSwinkels2021.IncentiveCompatibility
import MathematicalLibrary.Papers.ChadeSwinkels2021.Equilibrium
import MathematicalLibrary.Papers.ChadeSwinkels2021.Assumptions

/-!
REP: Section 3 and supplement S1.1. Elementary IC bounds and
measurability on the type interval. The compact contract closure in
ProfitableMenus uses these bounds. This batch is pending local compilation.
-/

open Set MeasureTheory

namespace ChadeSwinkels2021
noncomputable section

theorem zero_mem_typeSet : (0 : ℝ) ∈ typeSet := by
  simp [typeSet]

theorem one_mem_typeSet : (1 : ℝ) ∈ typeSet := by
  simp [typeSet]

theorem action_bounds {N : ℕ} (E : Environment N) (m : Strategy E)
    (θ : ℝ) (hθ : θ ∈ typeSet) :
    0 ≤ m.val.action θ ∧ m.val.action θ ≤ m.val.action 1 :=
  ⟨m.property.1 θ hθ,
    ic_action_mono E m.val m.property.2 hθ one_mem_typeSet hθ.2⟩

/-- Supporting-line inequality, i.e. the IC constraint in surplus coordinates. -/
theorem supporting_line_le {N : ℕ} (E : Environment N) (m : Strategy E)
    (x y : ℝ) (hx : x ∈ typeSet) (hy : y ∈ typeSet) :
    surplus E m.val y + (x-y) * m.val.action y ≤ surplus E m.val x := by
  have h := m.property.2 x hx y hy
  unfold surplus agentPayoff agentValue
  unfold agentPayoff agentValue at h
  linarith only [h]

theorem surplus_mono {N : ℕ} (E : Environment N) (m : Strategy E) :
    MonotoneOn (surplus E m.val) typeSet := by
  intro x hx y hy hxy
  have h := supporting_line_le E m y x hy hx
  have h' := mul_nonneg (sub_nonneg.mpr hxy) (m.property.1 x hx)
  linarith only [h, h']

theorem surplus_bounds {N : ℕ} (E : Environment N) (m : Strategy E)
    (θ : ℝ) (hθ : θ ∈ typeSet) :
    surplus E m.val 0 ≤ surplus E m.val θ ∧
      surplus E m.val θ ≤ surplus E m.val 1 :=
  ⟨surplus_mono E m zero_mem_typeSet hθ hθ.1,
    surplus_mono E m hθ one_mem_typeSet hθ.2⟩

theorem netTransfer_bounds {N : ℕ} (E : Environment N) (m : Strategy E)
    (θ : ℝ) (hθ : θ ∈ typeSet) :
    -surplus E m.val 1 ≤ netTransfer E m.val θ ∧
      netTransfer E m.val θ ≤ m.val.action 1 - surplus E m.val 0 := by
  have ha := action_bounds E m θ hθ
  have hv := surplus_bounds E m θ hθ
  have he := surplus_eq_scalar E m.val θ
  have hl := mul_nonneg hθ.1 ha.1
  have hu : θ * m.val.action θ ≤ m.val.action 1 := by
    calc
      θ * m.val.action θ ≤ 1 * m.val.action θ :=
        mul_le_mul_of_nonneg_right hθ.2 ha.1
      _ = m.val.action θ := one_mul _
      _ ≤ m.val.action 1 := ha.2
  constructor <;> linarith only [hv.1, hv.2, he, hl, hu]

theorem action_measurableOnTypes {N : ℕ} (E : Environment N) (m : Strategy E) :
    Measurable (fun θ : typeSet => m.val.action θ.val) := by
  apply Monotone.measurable
  intro x y hxy
  exact ic_action_mono E m.val m.property.2 x.property y.property hxy

theorem surplus_measurableOnTypes {N : ℕ} (E : Environment N) (m : Strategy E) :
    Measurable (fun θ : typeSet => surplus E m.val θ.val) := by
  apply Monotone.measurable
  intro x y hxy
  exact surplus_mono E m x.property y.property hxy

end
end ChadeSwinkels2021

#print axioms ChadeSwinkels2021.zero_mem_typeSet
#print axioms ChadeSwinkels2021.one_mem_typeSet
#print axioms ChadeSwinkels2021.action_bounds
#print axioms ChadeSwinkels2021.supporting_line_le
#print axioms ChadeSwinkels2021.surplus_mono
#print axioms ChadeSwinkels2021.surplus_bounds
#print axioms ChadeSwinkels2021.netTransfer_bounds
#print axioms ChadeSwinkels2021.action_measurableOnTypes
#print axioms ChadeSwinkels2021.surplus_measurableOnTypes
