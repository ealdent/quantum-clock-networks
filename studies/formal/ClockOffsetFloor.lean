import Formal.ClockOffsetDetectability

/-!
Keep the free energy of the physical rings in the
Hamiltonian. A lower bound for the ring operator lifts
through both banks, the pointer, the flags and the inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {D R : Type} [Fintype D] [Fintype R]

open Witness Selection
open scoped ComplexConjugate

theorem lower_hold (G : Operator R) (r : ℝ) (g : Lower G r) : Lower (hold D R G) r := by
  intro u
  rw [weight,dot,Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum,Complex.re_sum]
  simp only [held]
  exact sum_le_sum fun i _ => g (fun a => u (i,a))

theorem lower_first (G : Operator D) (r : ℝ) (g : Lower G r) :
    Lower (joined G (0:Operator R)) r := by
  intro u
  rw [weight,dot,Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (f:=fun i j => conj (u (i,j))*joined G 0 u (i,j)),mul_sum,Complex.re_sum]
  simp only [left_op]
  exact sum_le_sum fun j _ => g (fun i => u (i,j))

theorem lower_copies (G : Operator D) (m : ℕ) (h : Lower G 1) :
    Lower (copies G (Fin m)) (m:ℝ) := by
  intro u
  have e : (m:ℝ) * weight u = ∑ _i : Fin m, (1:ℝ) * weight u := by simp
  rw [e,copies,LinearMap.sum_apply,dot,Complex.re_sum]
  simp only [sum_apply,mul_sum,Complex.re_sum]
  rw [sum_comm]
  exact sum_le_sum fun i _ => by simpa only [dot,Complex.re_sum] using lower_site G 1 h i u

theorem floor_all (G : Operator D) (d : ℕ) [NeZero d] (h : Lower G 1) :
    Lower (liftDevice (deviceEnergy G d)) (2*↑(d-1)) :=
  lower_hold _ _ (lower_hold _ _ (lower_first _ _ (lower_pair _ _ (lower_copies G (d-1) h))))

end ClockNetwork.Offset
