import Formal.ClockWitnessPerfect

/-!
A memory that can predict every tick necessarily populates
all Fourier residues equally. The tick prior may be biased.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (Q : Meter d Y) (w : Tags d Y)

theorem flat (h : score Q w = mass w) (q : ZMod d) :
    weight (change w q) = mass w / d := by
  apply Complex.ofReal_injective
  rw [← dot_self,change,left_sum,mass,sum_div,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [right_sum,sum_eq_single i]
  · rw [← mul_assoc,← Complex.normSq_eq_conj_mul_self,four_unit,dot_self,
      ← Complex.ofReal_mul,one_div,inv_mul_eq_div]
  · exact fun j _ n => by rw [orthogonal Q w h (Ne.symm n),mul_zero]
  simp

end ClockNetwork.Witness
