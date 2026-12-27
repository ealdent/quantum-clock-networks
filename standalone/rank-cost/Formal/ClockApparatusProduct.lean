import Formal.ClockApparatusConservation

/-!
Adjoin an arbitrary finite timing reference in a pure
state. Product inputs inherit the system matrix elements
and add the reference's energy variance.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open Witness Selection
open scoped ComplexConjugate

def product (u : X → ℂ) (r : Y → ℂ) (z : X × Y) := u z.1*r z.2

variable (u v : X → ℂ) (r w : Y → ℂ)
theorem dot_product : dot (product u r) (product v w) = dot u v * dot r w := by
  rw [dot,dot,dot,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by simp only [product,map_mul]; ring

theorem mass_product : weight (product u r) = weight u * weight r := by
  apply Complex.ofReal_injective
  rw [← dot_self,dot_product,dot_self,dot_self,Complex.ofReal_mul]

variable (H : Operator X) (R : Operator Y) (e f : ℝ)
omit [Fintype X] [Fintype Y] in
theorem action :
    miss (joined H R) (e+f) (product u r) =
      product (miss H e u) r + product u (miss R f r) := by
  funext z
  have a (y : Y) : (fun x => product u r (x,y)) = r y • u := by
    funext x; exact mul_comm ..
  have b (x : X) : (fun y => product u r (x,y)) = u x • r := rfl
  simp only [Witness.miss,joined,LinearMap.coe_mk,AddHom.coe_mk,a,b,map_smul,Pi.sub_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add]
  simp only [product,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem orth_product (a : weight r = 1) (b : dot u v = 0) :
    dot (product u r) (miss (joined H R) (e+f) (product v r)) =
      dot u (miss H e v) := by
  rw [action,dot_add_r,dot_product,dot_product,b,dot_self,a,Complex.ofReal_one]
  ring

theorem centered_product (a : weight u = 1) (b : weight r = 1)
    (c : dot r (miss R f r) = 0) :
    Witness.error (joined H R) (e+f) (product u r) =
      Witness.error H e u + Witness.error R f r := by
  apply Complex.ofReal_injective
  have m := congrArg (starRingEnd ℂ) c
  rw [dual,map_zero] at m
  rw [Witness.error,action,← dot_self,dot_add_r,← dual _ (product (miss H e u) r + _),
    ← dual (product u (miss R f r)) _,dot_add_r,dot_add_r]
  simp only [dot_product,c,m,dot_self,mass_product,a,b,one_mul,mul_one,mul_zero,
    map_add,map_zero,Complex.conj_ofReal,Witness.error,Complex.ofReal_add]
  ring

end ClockNetwork.Apparatus
