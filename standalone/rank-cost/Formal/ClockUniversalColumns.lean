import Formal.ClockUniversalModel

/-!
Enlarge each clock cell by an arbitrary ancillary vector.
The common observable is a single linear map on this
entire space. Keep its off-diagonal entries as well.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Witness
variable (L : Model d X Y) (T : Operator (Space d X × Y))

def col (p : Choice d) (l : Flags) (r : Y → ℂ) :=
  Apparatus.product (cell L.A L.B p l) r
def entry (p q : Choice d) (l m : Flags) (r s : Y → ℂ) :=
  dot (col L p l r) (T (col L q m s))

omit [Fintype X] [Fintype Y] in
theorem tensor_action (H : Operator X) (R : Operator Y) (u : X → ℂ) (r : Y → ℂ) :
    joined H R (Apparatus.product u r) =
      Apparatus.product (H u) r + Apparatus.product u (R r) := by
  funext z
  have a (y : Y) : (fun x => Apparatus.product u r (x,y)) = r y • u := by
    funext x;exact mul_comm ..
  have b (x : X) : (fun y => Apparatus.product u r (x,y)) = u x • r := rfl
  simp only [joined,LinearMap.coe_mk,AddHom.coe_mk,a,b,map_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  simp only [Apparatus.product]
  ring

omit [Fintype X] [Fintype Y] in
theorem tensor_left (H : Operator X) (u : X → ℂ) (r : Y → ℂ) :
    joined H 0 (Apparatus.product u r) = Apparatus.product (H u) r := by
  rw [tensor_action]
  simp [show Apparatus.product u (0:Y → ℂ) = 0 by funext t;simp [Apparatus.product]]

def dialAt (i : Bool) (p : Choice d) := if i then p.1 else p.2

omit [NeZero d] in
theorem at_both (i : Bool) (p : Choice d) :
    arrange i (dialAt i p) (dialAt (!i) p) = p := by cases i <;> rfl

theorem apply_sharp (i : Bool) (p : Choice d) (l : Flags) (x : ZMod d) :
    sourceTerm i (Meter.ket x) (cell L.A L.B p l) =
      if Offset.ready i l ∧ dialAt i p ≠ x then cell L.A L.B p l else 0 := by
  have w := basis_term L.A L.B i (dialAt i p) (dialAt (!i) p) l x
  rwa [at_both] at w

end ClockNetwork.Universal
