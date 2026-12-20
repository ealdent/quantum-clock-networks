import Formal.ClockBinaryPurityTickets

/-!
The flag transport acts by an isometry on each row of the
clock. Orthogonal initial pointers remain orthogonal in any two
lifted modes and after selecting the completion light.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryPurity
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Challenge Storage Selection Spectrum
variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (A B : Family (ZMod d) X) (φ ψ : Source d)

variable (w z : Device d X → ℂ) (f g : Flags → ℂ)

theorem row_mode (p : Choice d) (l : Flags) :
    row (Spectrum.mode A B φ ψ w f) p l =
      (f l * inputs φ ψ p) • Spectrum.track A B p l w := by
  funext k
  rw [row,Spectrum.mode,sum_apply,sum_eq_single l]
  · simp [Spectrum.entry,mul_assoc]
  · intro m _ h
    simp [Spectrum.entry,Ne.symm h]
  simp

theorem mode_dot (q : dot w z = 0) : dot (Spectrum.mode A B φ ψ w f)
    (Spectrum.mode A B φ ψ z g) = 0 := by
  rw [Offset.split_dot]
  apply sum_eq_zero
  intro p _
  apply sum_eq_zero
  intro l _
  rw [row_mode,row_mode,dot_scale_l,dot_scale_r,Spectrum.preserves,q,mul_zero,mul_zero]

omit [Fintype X] in
theorem lit_row (u : Space d X → ℂ) (p : Choice d) (l : Flags) :
    row (lamp d X u) p l = if l.2.2 then row u p l else 0 := by
  funext k
  by_cases e : l.2.2 = true <;> simp [row,lamp_at,e]

theorem lit_dot (q : dot w z = 0) : dot (lamp d X (Spectrum.mode A B φ ψ w f))
    (lamp d X (Spectrum.mode A B φ ψ z g)) = 0 := by
  rw [Offset.split_dot]
  apply sum_eq_zero
  intro p _
  apply sum_eq_zero
  intro l _
  rw [lit_row,lit_row]
  split
  · rw [row_mode,row_mode,dot_scale_l,dot_scale_r,Spectrum.preserves,q,mul_zero,mul_zero]
  simp [dot]

end ClockNetwork.BinaryPurity
