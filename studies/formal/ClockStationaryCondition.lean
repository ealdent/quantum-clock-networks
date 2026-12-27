import Formal.ClockStationaryObservable

/-!
Condition a pure joint state on a specified vector of the other
system. All formulas use unnormalized vectors, including zero outcomes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

open Witness Selection
open scoped ComplexConjugate
variable (v : Y → ℂ)
def condition : Offset.Map (X × Y) X where
  toFun u x := dot v (fun y => u (x,y))
  map_add' u w := funext fun x => dot_add_r v (fun y => u (x,y)) (fun y => w (x,y))
  map_smul' c u := funext fun x => dot_scale_r v (fun y => u (x,y)) c

variable (u : X × Y → ℂ)

omit [Fintype X] in
theorem sum_condition :
    condition v u = ∑ y, conj (v y) • (fun x => u (x,y)) := by
  funext x
  simp only [condition,LinearMap.coe_mk,AddHom.coe_mk,dot,sum_apply,Pi.smul_apply,smul_eq_mul]

omit [Fintype X] in
theorem left (M : Operator X) :
    condition v (joined M 0 u) = M (condition v u) := by
  rw [sum_condition,sum_condition,map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_smul]
    simp only [joined,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.zero_apply,Pi.zero_apply,add_zero]

omit [Fintype X] in
theorem right {R : Operator Y} (r : SymmetricOp R) :
    condition v (joined 0 R u) = condition (R v) u := by
  funext x
  simp only [condition,LinearMap.coe_mk,AddHom.coe_mk,joined,LinearMap.zero_apply,Pi.zero_apply,zero_add]
  exact r _ _

end ClockNetwork.Stationary
