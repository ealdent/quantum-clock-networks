import Formal.ClockUniversalCell

/-!
The two side controls preserve inner products on all
coordinates. This permits computing a column of the full
constraint operator without a spectral approximation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Witness
def Exact (U : Operator X) := ∀ u v, dot (U u) (U v) = dot u v

variable (U : Operator X) (h : Exact U)
include h
theorem on_left : Exact (joined U (0:Operator Y)) := by
  intro u v
  rw [dot,dot,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (f:=fun x y => starRingEnd ℂ (u (x,y))*v (x,y))]
  refine sum_congr rfl fun y _ => ?_
  simp only [left_op]
  exact h (fun x => u (x,y)) (fun x => v (x,y))

theorem on_right : Exact (joined (0:Operator Y) U) := by
  intro u v
  rw [dot,dot,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  simp only [joined,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.zero_apply,Pi.zero_apply,zero_add]
  exact h (fun x => u (y,x)) (fun x => v (y,x))
omit h

variable (A B : Family (ZMod d) X) (x : ZMod d)
theorem first_exact : Exact (first A x) :=
  on_left _ (on_left _ (preserves A (fun i => x*i)))

theorem second_exact : Exact (second B x) :=
  on_left _ (on_right _ (preserves B (fun i => (-x)*i)))

open Selection
variable (u v a b : X → ℂ)

include h in
theorem send (e : v = U u) : dot (-(U u)) (b-U a) = dot u a - dot v b := by
  have f (p q : X → ℂ) : dot (-p) q = -dot p q := by simp [dot]
  rw [f,dot_sub_r,h u a,e]
  ring

include h in
theorem receive (e : v = U u) : dot v (b-U a) = dot v b - dot u a := by
  rw [dot_sub_r,e,h u a]

end ClockNetwork.Universal
