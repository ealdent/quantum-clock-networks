import Formal.ClockOffsetGate

/-!
Adding phase functions composes the gates. Negating the
phase is both the adjoint and a two-sided inverse, so
inner products are preserved on the entire physical space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable {K : Type} [Fintype K] [DecidableEq K]

open scoped ComplexConjugate
variable (A : Family K X) (f g : K → ZMod d) (u v : X → ℂ)

theorem serial : gate A f (gate A g u) = gate A (f+g) u := by
  rw [apply_gate,apply_gate A (f+g)]
  simp only [gate_coordinate]
  rw [apply_gate A g u]
  funext x
  simp only [Pi.add_apply,expand,add_assoc,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by rw [phase_add];ring

theorem trivial_gate : gate A (0 : K → ZMod d) u = u := by
  simp only [apply_gate,Pi.zero_apply,phase_zero,sub_self,zero_mul,expand_eq,zero_smul,
    sum_const_zero,add_zero]

theorem round_trip : gate A (-f) (gate A f u) = u := by
  rw [serial,neg_add_cancel,trivial_gate]

theorem undo : gate A f (gate A (-f) u) = u := by
  rw [serial,add_neg_cancel,trivial_gate]

theorem adjoint : dot (gate A f u) v = dot u (gate A (-f) v) := by
  rw [apply_gate,apply_gate,← dual v _,Selection.dot_add_r,map_add,dual v u,
    dual v _,Selection.dot_add_r,left_sum,right_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [map_mul,map_sub,map_one,dual,Pi.neg_apply,phase_neg];ring

theorem preserves : dot (gate A f u) (gate A f v) = dot u v := by
  rw [adjoint,round_trip]

theorem norm_gate : weight (gate A f u) = weight u := by
  apply Complex.ofReal_injective
  rw [← dot_self,← dot_self,preserves]

end ClockNetwork.Offset
