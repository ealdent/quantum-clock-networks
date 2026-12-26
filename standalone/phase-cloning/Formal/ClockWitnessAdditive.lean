import Formal.ClockWitnessBundle

/-!
Allow any finite memory Hamiltonian. It acts on a tensor factor
independent of the two clocks, which can themselves be high dimensional.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open scoped ComplexConjugate
variable (F : Operator X) (H : Operator Y) (e : ℝ)

def joined : Operator (X × Y) where
  toFun w z := F (fun x => w (x,z.2)) z.1 + H (fun y => w (z.1,y)) z.2
  map_add' u v := by
    funext z
    change F ((fun x => u (x,z.2))+(fun x => v (x,z.2))) _ +
      H ((fun y => u (z.1,y))+(fun y => v (z.1,y))) _ = _
    rw [map_add,map_add]
    simp only [Pi.add_apply]; ring
  map_smul' c u := by
    funext z
    change F (c • fun x => u (x,z.2)) _ + H (c • fun y => u (z.1,y)) _ = _
    rw [map_smul,map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem joined_sym (f : SymmetricOp F) (h : SymmetricOp H) : SymmetricOp (joined F H) := by
  intro u v
  rw [dot,dot,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [joined,LinearMap.coe_mk,AddHom.coe_mk,map_add,mul_add,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_comm,sum_comm (f:=fun x y => conj (F (fun a => u (a,y)) x)*v (x,y))]
    exact sum_congr rfl fun y _ => f (fun x => u (x,y)) (fun x => v (x,y))
  exact sum_congr rfl fun x _ => h (fun y => u (x,y)) (fun y => v (x,y))

def miss (F : Operator X) (e : ℝ) (u : X → ℂ) := F u - (e:ℂ) • u
def error (F : Operator X) (e : ℝ) (u : X → ℂ) := weight (miss F e u)

theorem error_zero (u : X → ℂ) : error F e u = 0 ↔ Eigen F e u := by
  rw [error,Selection.weight_zero,miss,sub_eq_zero];rfl

theorem error_nn (u : X → ℂ) : 0 ≤ error F e u := weight_nn _

theorem error_scale (u : X → ℂ) (c : ℂ) :
    error F e (c • u) = Complex.normSq c * error F e u := by
  have a : miss F e (c • u) = c • miss F e u := by
    rw [miss,miss,map_smul,smul_sub,smul_comm (e:ℂ)]
  simp only [error,a,weight,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum]

end ClockNetwork.Witness
