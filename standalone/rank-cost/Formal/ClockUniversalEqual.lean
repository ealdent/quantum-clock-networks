import Formal.ClockUniversalTogether

/-!
Equate the response operators at the endpoints of
each nonzero matrix element of the combined change.
The equality holds before specifying a reference state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus Selection
open scoped ComplexConjugate
variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y)) (t : Sharp L T)
variable (φ ψ : Source d) (h : weight φ = 1) (k : weight ψ = 1)
variable (p q : Choice d) (w : p ≠ q)

include d2 t h k w
theorem shift_amplitude (r s : Y → ℂ) :
    dot (col L p start r) (T (shiftPins φ ψ (col L q start s))) =
    (link true p q φ + link false p q ψ) * dot r (response L T p s) := by
  rw [shiftPins,change_pair,change_pair,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.sub_apply,map_add,map_sub,map_sub,dot_add_r,dot_sub_r,dot_sub_r,
    off_amplitude d2 L T t _ p q _ _ _ w h,off_amplitude d2 L T t _ p q _ _ _ w (ket_unit _),
    off_amplitude d2 L T t _ p q _ _ _ w k,off_amplitude d2 L T t _ p q _ _ _ w (ket_unit _),
    no_link _ _ _ w,no_link _ _ _ w,zero_mul,sub_zero,sub_zero,add_mul]

theorem linked (e : Effect T) (c : Commute (jointLaw L φ ψ) T)
    (nz : link true p q φ + link false p q ψ ≠ 0) :
    response L T p = response L T q := by
  apply LinearMap.ext
  intro s
  apply Apparatus.equal
  intro r
  apply congrArg Complex.re
  apply mul_left_cancel₀ nz
  have g := congrArg (starRingEnd ℂ) (shift_amplitude d2 L T t φ ψ h k q p (Ne.symm w) s r)
  rw [dual,← e.herm,transfer (shift_herm φ ψ) (shift_allowed L T φ ψ t c),
    shift_amplitude d2 L T t φ ψ h k p q w,map_mul,map_add,
    reverse_link,reverse_link,dual,← (responds L T q e).herm] at g
  exact g

end ClockNetwork.Universal
