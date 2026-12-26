import Formal.ClockUniversalStructure

/-!
At the start, varying one pin from a sharp value
to the uniform superposition couples every pair of values
on that wire. The opposite source remains fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (L : Model d X Y) (i : Bool) (x y : ZMod d) (r : Y → ℂ)
theorem zero_cell :
    sourceTerm i (Meter.ket 0) (cell L.A L.B (arrange i x y) start) =
      if x=0 then 0 else cell L.A L.B (arrange i x y) start := by
  rw [basis_term]
  have g : Offset.ready i start := by cases i <;> rfl
  by_cases z : x=0 <;> simp [g,z]

theorem superposition :
    change i (Offset.flat d) (Meter.ket 0) (col L (arrange i x y) start r) =
      (if x=0 then col L (arrange i x y) start r else 0)
        - (1/(d:ℂ)) • ∑ z, col L (arrange i z y) start r := by
  have g : Offset.ready i start := by cases i <;> rfl
  rw [change,col,tensor_left,LinearMap.sub_apply,flat_term _ _ _ _ _ _ g,zero_cell]
  let V := tensor (Space d X) r
  change V (_ - _) = _
  by_cases b : x=0
  · rw [if_pos b,if_pos b,sub_zero,map_sub,map_smul,map_sum]
    rfl
  rw [if_neg b,if_neg b,sub_right_comm,sub_self,map_sub,map_zero,map_smul,map_sum]
  rfl

omit [NeZero d] in
theorem different_choice (w : ZMod d) (h : x ≠ w) :
    arrange i x y ≠ arrange i w y := fun e => h ((arranged ..).mp e).1

end ClockNetwork.Universal
