import Formal.ClockOffsetLaw

/-!
Every finite family of linear constraints yields a
Hermitian positive operator. The codomain can differ
from the physical Hilbert space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {D R : Type} [Fintype D] [Fintype R]

open scoped ComplexConjugate
abbrev Map (D R : Type) := (D → ℂ) →ₗ[ℂ] (R → ℂ)
variable (T : Map D R)

def back : Map R D where
  toFun v x := dot (T (Meter.ket x)) v
  map_add' _ _ := funext fun _ => Selection.dot_add_r ..
  map_smul' _ _ := funext fun _ => Selection.dot_scale_r ..

def gram := (back T).comp T

omit [Fintype R] in
theorem sum_kets (u : D → ℂ) : expand Meter.ket u = u := by
  funext x
  simp [expand,Meter.ket]

theorem pairing (u : D → ℂ) (v : R → ℂ) :
    dot u (back T v) = dot (T u) v := by
  have h : T u = expand (fun i => T (Meter.ket i)) u := by
    conv_lhs => rw [← sum_kets u,expand_eq,map_sum]
    rw [expand_eq]
    exact sum_congr rfl fun i _ => map_smul ..
  rw [h,left_sum];rfl

theorem form (u v : D → ℂ) : dot u (gram T v) = dot (T u) (T v) := pairing ..

theorem gram_sym : SymmetricOp (gram T) := by
  intro u v
  rw [form,← dual v (gram T u),form,dual]

theorem gram_zero (u : D → ℂ) : gram T u = 0 ↔ weight (T u) = 0 := by
  constructor
  · intro h
    have g := form T u u
    rw [h,dot_self] at g
    simpa [dot] using g.symm
  rw [Selection.weight_zero]
  intro h
  rw [gram,LinearMap.comp_apply,h,map_zero]

end ClockNetwork.Offset
