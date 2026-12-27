import Formal.ClockMonitorMidpoint

/-!
A diagonal reading preserves the ready state projector.
Bank controls carry the pointer unchanged. Thus the
common graph can only see the final comparison.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Monitor
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Selection
variable (f : Bool → ZMod d → ℝ) (b : ℝ) (k : close f b)
variable (A B : Family (ZMod d) X)
variable (c : Bool)
abbrev applyFace (X : Type) := Flag.lift (hand f) X

omit [Fintype X] [NeZero d] in
theorem face_value (u : Device d X → ℂ) (z : Device d X) :
    face f c X u z = (f c z.2:ℂ)*u z := rfl

omit [Fintype X] [NeZero d] in
theorem row_action (u : Space d X → ℂ) (p : Choice d) (l : Flags) :
    row (applyFace f X u) p l = face f l.2.2 X (row u p l) := rfl

theorem face_sym : SymmetricOp (face f c X) := paint_sym _
theorem apply_sym : SymmetricOp (applyFace f X) :=
  Flag.lift_symmetric _ (paint_sym _)

omit [Fintype X] [NeZero d] in
theorem carrier (G : Operator (X × X)) (u : Device d X → ℂ) :
    face f c X (Witness.joined G 0 u) = Witness.joined G 0 (face f c X u) := by
  funext z
  rw [face_value,left_op,left_op]
  change _ = G ((f c z.2:ℂ) • (fun x => u (x,z.2))) z.1
  rw [map_smul,Pi.smul_apply,smul_eq_mul]

theorem fixed_initial : face f false X (initialState A B) =
    (f false 0:ℂ) • initialState A B := by
  funext z
  rw [face_value,Pi.smul_apply,smul_eq_mul]
  by_cases p : 0 = z.2
  · rw [p]
  simp [initialState,signal,Offset.attach,Meter.ket,p]

theorem start_row (u : Device d X → ℂ) :
    face f false X (u-dot (initialState A B) u • initialState A B) =
      face f false X u - dot (initialState A B) (face f false X u) • initialState A B := by
  rw [map_sub,map_smul,face_sym f false,fixed_initial,dot_scale_l,Complex.conj_ofReal,
    smul_comm,mul_smul]

end ClockNetwork.Monitor
