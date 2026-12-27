import Formal.ClockUniversalGraph

/-!
On every ready word the private penalty is the
pin projection itself. Expose its wire in the full
Hamiltonian, with no assumption on other coordinates.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Selection
variable (φ : Source d) (h : weight φ = 1)

include h in
theorem pin_form (u v : Source d) :
    dot (pin φ u) (pin φ v) = dot u (pin φ v) := by
  have f : dot φ (pin φ v) = 0 := by
    rw [Offset.pin,LinearMap.sub_apply,Module.End.one_apply,outer_apply,dot_sub_r,
      dot_scale_r,dot_self,h,Complex.ofReal_one,mul_one,sub_self]
  rw [show pin φ u = u-dot φ u • φ from rfl,dot_sub_l,dot_scale_l,f,mul_zero,sub_zero]

def wires (i : Bool) : LocalLabels d X ≃ Space d X where
  toFun t := (arrange i t.2.2.2 t.2.1,t.1,t.2.2.1)
  invFun t := (t.2.1,(if i then t.1.2 else t.1.1),t.2.2,(if i then t.1.1 else t.1.2))
  left_inv _ := by cases i <;> rfl
  right_inv _ := by cases i <;> rfl

variable (i : Bool) (u : Space d X → ℂ)
include h
theorem wire_action :
    sourceTerm i φ u = fun t => localTests i (pin φ) u ((wires i).symm t) := by
  apply Apparatus.equal
  intro v
  apply congrArg Complex.re
  rw [sourceTerm,Offset.form,dot,dot,← Equiv.sum_comp (wires i)]
  simp only [Equiv.symm_apply_apply]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => ?_
  by_cases b : Offset.ready i l
  · simp only [localTests,LinearMap.coe_mk,AddHom.coe_mk,if_pos b]
    exact pin_form φ h (port v i l y k) (port u i l y k)
  simp [localTests,b]

end ClockNetwork.Universal
