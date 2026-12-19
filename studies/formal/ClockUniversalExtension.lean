import Formal.ClockUniversalBySite

/-!
The support equalities are sufficient. Control the
reference by the original input dials. All the additional
private terms then commute separately with the detector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Witness Apparatus
variable (L : Model d X Y) (Q : Choice d → Operator Y) (i : Bool) (φ ψ : Source d)
omit [Fintype Y] [NeZero d] in
theorem respect_ket (x : ZMod d) : respects i (Meter.ket x) Q := by
  intro a b g h y
  have e : x=a := by simpa [Meter.ket] using g
  have f : x=b := by simpa [Meter.ket] using h
  rw [← e,← f]

theorem adjust (h : weight φ = 1) (e : respects i φ Q) :
    Commute (change i φ (Meter.ket 0)) (controlled Q X) := by
  rw [change_pair]
  exact (by_site _ _ (neighbors i φ h Q e)).sub_left
    (by_site _ _ (neighbors i (Meter.ket 0) (ket_unit _) Q (respect_ket Q i 0)))

theorem extra (g : ∀ p, Commute L.ref (Q p))
    (h : weight φ = 1) (k : weight ψ = 1)
    (b : respects true φ Q) (v : respects false ψ Q) :
    Commute (jointLaw L φ ψ) (controlled Q X) := by
  have t := ((adjust (X:=X) Q _ _ h b).add_left (adjust (X:=X) Q _ _ k v)).smul_left (L.a:ℂ)
  rw [← shiftPins,← together L] at t
  have f := t.add_left (control_allowed L Q g 0 0)
  rwa [sub_add_cancel] at f

end ClockNetwork.Universal
