import Formal.ClockArithmeticQubits

/-!
An energy collision is an integer relation. Keep the five integer
levels in the remainder and treat each nonlinear family together.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Capacity
open Readout Resonance Register Offset Apparatus

open Compressed Grouped Spectrum Arithmetic
variable {n : ℕ} (y z : Store n)

def diff (j : Fin 28) := Compressed.slot y j - Compressed.slot z j

def rest := 2*(diff y z 7+2*diff y z 12+3*diff y z 16+4*diff y z 21) -
  5*(∑ i, diff y z i)

def block {k : ℕ} (f : Fin k → Fin 28) (i : Fin k) := 2*diff y z (f i)

theorem subtract_price (a : ℝ) :
    2*(Compressed.price n a y-Compressed.price n a z) =
      a * ∑ i, (2*levels i-5)*(diff y z i:ℝ) := by
  rw [Compressed.price_eq,Compressed.price_eq,← mul_sub,← sum_sub_distrib,mul_left_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold diff Compressed.slot
  push_cast
  ring

set_option maxHeartbeats 1700000 in
theorem split (u : Fin 28 → ℤ) :
    (∑ i, (2*levels i-5)*(u i:ℝ)) =
    blend (levels ∘ idx0) (fun i => 2*u (row0 i)) +
    blend (levels ∘ idx3) (fun i => 2*u (row3 i)) +
    blend (levels ∘ idx5) (fun i => 2*u (row5 i)) +
    blend (levels ∘ idx1) (fun i => 2*u (row1 i)) +
    blend (levels ∘ idx2) (fun i => 2*u (row2 i)) +
    blend (levels ∘ idx4) (fun i => 2*u (row4 i)) +
    ((2*(u 7+2*u 12+3*u 16+4*u 21)-5*(∑ i, u i):ℤ):ℝ) := by
  simp only [blend,idx0,idx1,idx2,idx3,idx4,idx5,
    row0,row1,row2,row3,row4,row5,Function.comp_apply,
    levels,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_succ,Matrix.cons_val_zero]
  push_cast
  ring!

theorem collision {a : ℝ} (h : a ≠ 0) (e : Compressed.price n a y = Compressed.price n a z) :
    relation (block y z row0) (block y z row1) (block y z row2)
      (block y z row3) (block y z row4) (block y z row5) (rest y z) := by
  have m := subtract_price y z a
  rw [e,sub_self,mul_zero,split] at m
  exact (mul_eq_zero.mp m.symm).resolve_left h

end ClockNetwork.Capacity
