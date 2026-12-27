import Formal.ClockUnitaryClockEnergy

/-!
The integer step belongs to a continuous one-parameter phase group. The same basis works for every time and every input vector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V A B H K D : Mat X} {z : ℂ} {x y : X → ℂ}
variable {n i j : ℕ}
open ToneRead (spin)
variable {F : X → ℝ} {t s : ℝ}

theorem sum_time (F : X → ℝ) (s t : ℝ) :
    phases F (s+t) = phases F s * phases F t := by
  simp only [phases,Matrix.diagonal_mul_diagonal,mul_add,ToneRead.add]

omit [Fintype X] in
theorem zero (F : X → ℝ) : phases F 0 = 1 := by
  rw [phases,← Matrix.diagonal_one]
  congr 1
  funext i
  simp [spin,rotation]

omit [Fintype X] in
theorem negative (F : X → ℝ) (t : ℝ) : phases F (-t) = (phases F t)ᴴ := by
  rw [phases,phases,Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  simp only [Pi.star_apply,Complex.star_def,ToneRead.conj_spin,mul_neg]

theorem pow_time (F : X → ℝ) (t : ℝ) (n : ℕ) :
    (phases F t)^n = phases F (n*t) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,zero,pow_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,sum_time]

def evolution (V : Mat X) (F : X → ℝ) (t : ℝ) := V * phases F t * Vᴴ

theorem group (v : BasisChange V) (F : X → ℝ) (s t : ℝ) :
    evolution V F (s+t) = evolution V F s * evolution V F t := by
  simp only [evolution,sum_time,mul_assoc]
  rw [← mul_assoc Vᴴ,show Vᴴ * V = 1 from v,one_mul]

theorem unitary (v : BasisChange V) (F : X → ℝ) (t : ℝ) :
    BasisChange (evolution V F t) :=
  UnitaryAverage.compose (UnitaryAverage.compose v (shift F t)) (CycleMaximum.dual v)

theorem continuous (V : Mat X) (F : X → ℝ) : Continuous (evolution V F) := by
  have h : Continuous (phases F) := by
    apply continuous_matrix
    intro i j
    simp only [phases,Matrix.diagonal_apply,spin,rotation]
    split <;> fun_prop
  exact (continuous_const.mul h).mul continuous_const

end ClockNetwork.UnitaryClock
