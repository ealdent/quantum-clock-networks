import Formal.ClockUniversalDial

/-!
At any pair of basis settings the private terms are
diagonal on the source wires. A detector with direct access
to them can read the dials without disturbing the law.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Witness Selection
variable (p : Choice d)
theorem pin_component (z : ZMod d) (u : Source d) (x : ZMod d) :
    pin (Meter.ket z) u x = if x=z then 0 else u x := by
  rw [Offset.pin,LinearMap.sub_apply,Module.End.one_apply,outer_apply,Flag.basis_dot]
  by_cases h : x=z
  · simp [h,Meter.ket]
  simp [h,Meter.ket,Ne.symm h]

theorem dial_pin (i : Bool) (z : ZMod d) :
    Commute (sourceTerm (X:=X) i (Meter.ket z)) (readDial p _) := by
  apply LinearMap.ext
  intro u
  funext w
  obtain ⟨⟨m,y,k,x⟩,rfl⟩ := (wires i).surjective w
  rw [Module.End.mul_apply,Module.End.mul_apply,wire_action _ (ket_unit _),
    wire_action _ (ket_unit _)]
  simp only [readDial,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]
  change (if Offset.ready i m then
      pin (Meter.ket z) (port (readDial p _ u) i m y k) x else 0) =
    (if arrange i x y=p then
      (if Offset.ready i m then pin (Meter.ket z) (port u i m y k) x else 0) else 0)
  rw [pin_component,pin_component]
  simp only [port,readDial,LinearMap.coe_mk,AddHom.coe_mk]
  split_ifs <;> rfl

variable (L : Model d X Y) (x y : ZMod d)
theorem dial_commutes :
    Commute (jointLaw L (Meter.ket x) (Meter.ket y)) (joined (readDial p _) 0) :=
  lift_commute _ _ _ _ ((dial_free p _).add_left
    ((((dial_common p _ _).add_left (dial_pin p true x)).add_left
      (dial_pin p false y)).smul_left (L.a:ℂ))) (Commute.zero_right _)

end ClockNetwork.Universal
