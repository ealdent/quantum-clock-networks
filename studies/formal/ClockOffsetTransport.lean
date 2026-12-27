import Formal.ClockOffsetInitial

/-!
An energy estimate must handle arbitrary inputs on each
edge of the flag graph. These lifted unitaries preserve
norms even when the other factor is entangled with them.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {D R : Type} [Fintype D] [Fintype R]

open Witness
def Isometric (U : Operator D) := ∀ u, weight (U u) = weight u

variable (U : Operator D) (h : Isometric U)
include h

theorem first_lift : Isometric (joined U (0:Operator R)) := by
  intro v
  rw [weight,weight,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (f:=fun x y => Complex.normSq (v (x,y)))]
  refine sum_congr rfl fun y _ => ?_
  simp only [joined,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.zero_apply,Pi.zero_apply,add_zero]
  exact h (fun x => v (x,y))

theorem second_lift : Isometric (joined (0:Operator R) U) := by
  intro v
  rw [weight,weight,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  simp only [joined,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.zero_apply,Pi.zero_apply,zero_add]
  exact h (fun x => v (y,x))
omit h

variable {d : ℕ} [NeZero d] (A : Family (ZMod d) D) (x : ZMod d)
theorem first_norm : Isometric (first A x) :=
  first_lift _ (first_lift _ (norm_gate A _))

theorem second_norm : Isometric (second A x) :=
  first_lift _ (second_lift _ (norm_gate A _))

theorem write_norm : Isometric (write A) := norm_gate _ _

end ClockNetwork.Offset
