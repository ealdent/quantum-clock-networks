import Formal.ClockUniversalAmplitude

/-!
Turn both sources at once. The difference from the
baseline is the sum of the two private differences,
multiplied by the same nonzero coupling.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Witness Selection
variable (L : Model d X Y) (T : Operator (Space d X × Y)) (φ ψ : Source d)
def shiftPins : Operator (Space d X × Y) :=
  change true φ (Meter.ket 0) + change false ψ (Meter.ket 0)

theorem shift_herm : SymmetricOp (shiftPins (X:=X) (Y:=Y) φ ψ) := by
  intro u v
  rw [shiftPins,LinearMap.add_apply,LinearMap.add_apply,dot_add_r,dot_plus,
    change_herm _ _ _ u v,change_herm _ _ _ u v]

theorem together :
    jointLaw L φ ψ - jointLaw L (Meter.ket 0) (Meter.ket 0) =
      (L.a:ℂ) • shiftPins (X:=X) (Y:=Y) φ ψ := by
  apply LinearMap.ext
  intro u
  funext t
  simp only [jointLaw,Offset.joint,Offset.law,shiftPins,change,joined,LinearMap.coe_mk,
    AddHom.coe_mk,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.zero_apply,Pi.zero_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem shift_allowed (t : Sharp L T) (c : Commute (jointLaw L φ ψ) T) :
    Commute (shiftPins φ ψ) T := by
  have g := c.sub_left (base L T t)
  rw [together] at g
  apply LinearMap.ext
  intro w
  have h := commute_apply _ _ g w
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul] at h
  exact smul_right_injective _ (by exact_mod_cast L.active : (L.a:ℂ) ≠ 0) h

omit [Fintype Y] in
theorem change_pair (i : Bool) :
    change (X:=X) (Y:=Y) i φ ψ = joined (sourceTerm i φ) 0 - joined (sourceTerm i ψ) 0 := by
  apply LinearMap.ext
  intro u
  funext t
  rw [LinearMap.sub_apply,Pi.sub_apply,change,left_op,left_op,left_op]
  rfl

omit [NeZero d] in
theorem no_link (i : Bool) (p q : Choice d) (w : p ≠ q) :
    link i p q (Meter.ket 0) = 0 := by
  by_cases h : dialAt (!i) p = dialAt (!i) q
  · by_cases b : (0:ZMod d) = dialAt i p
    · have g : (0:ZMod d) ≠ dialAt i q := by rw [b];exact unequal i p q w h
      simp [link,Meter.ket,g]
    simp [link,Meter.ket,b]
  simp [link,h]

end ClockNetwork.Universal
