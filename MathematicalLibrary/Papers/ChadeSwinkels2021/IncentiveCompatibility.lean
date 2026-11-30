import MathematicalLibrary.Papers.ChadeSwinkels2021.Menus
import MathematicalLibrary.Papers.BergemannBonattiSmolin2026.ScreeningReplication

/-!
# REP — Section 3, p. 1271, footnote 14
The source invokes standard scalar IC: monotone action and integral
envelope. Absorb U(a) into a net transfer. Reuse the verified scalar
envelope rather than reproduce the same argument. The initial utility
is arbitrary, not normalized to zero: no per-firm IR assumption is used.
-/

open MeasureTheory

namespace ChadeSwinkels2021
noncomputable section


theorem ic_iff_scalar {N : ℕ} (E : Environment N) (m : Menu) :
    IsIC E m ↔ BBS2026.ScreeningReplication.IsIC m.action (netTransfer E m) := by
  constructor
  · intro h θ hθ r hr
    have hh := h θ hθ r hr
    unfold agentPayoff agentValue at hh
    unfold netTransfer
    linarith only [hh]
  · intro h θ hθ r hr
    have hh := h θ hθ r hr
    unfold netTransfer at hh
    unfold agentPayoff agentValue
    linarith only [hh]

theorem ic_action_mono {N : ℕ} (E : Environment N) (m : Menu) (h : IsIC E m) :
    MonotoneOn m.action typeSet :=
  BBS2026.ScreeningReplication.ic_quality_monotone _ _ ((ic_iff_scalar E m).1 h)

theorem ic_envelope {N : ℕ} (E : Environment N) (m : Menu)
    (hf : Feasible m) (h : IsIC E m) (θ : ℝ) (hθ : θ ∈ typeSet) :
    surplus E m θ = surplus E m 0 + ∫ r in (0 : ℝ)..θ, m.action r := by
  have hh := BBS2026.ScreeningReplication.ic_envelope m.action (netTransfer E m) hf
    ((ic_iff_scalar E m).1 h) θ hθ
  rw [surplus_eq_scalar, surplus_eq_scalar]
  simp only [zero_mul, zero_sub]
  exact hh

theorem envelope_iff_ic {N : ℕ} (E : Environment N) (m : Menu)
    (hf : Feasible m) :
    IsIC E m ↔ MonotoneOn m.action typeSet ∧
      (∀ θ ∈ typeSet, surplus E m θ =
        surplus E m 0 + ∫ r in (0 : ℝ)..θ, m.action r) := by
  constructor
  · intro h
    exact ⟨ic_action_mono E m h, ic_envelope E m hf h⟩
  · rintro ⟨hm, he⟩
    apply (ic_iff_scalar E m).2
    have hc := (BBS2026.ScreeningReplication.envelope_implements m.action hm hf).1
    intro θ hθ r hr
    have h := hc θ hθ r hr
    have hθ' := he θ hθ
    have hr' := he r hr
    rw [surplus_eq_scalar] at hθ' hr'
    unfold BBS2026.ScreeningReplication.envelopeTransfer BBS2026.ScreeningReplication.envelopeRent at h
    linarith only [h, hθ', hr']

end
end ChadeSwinkels2021

#print axioms ChadeSwinkels2021.ic_iff_scalar
#print axioms ChadeSwinkels2021.ic_action_mono
#print axioms ChadeSwinkels2021.ic_envelope
#print axioms ChadeSwinkels2021.envelope_iff_ic
