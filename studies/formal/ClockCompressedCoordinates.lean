import Formal.ClockCompressedBin

/-!
For each nonlinear factor retain differences from its last root.
Double the rational remainder so all 18 entries are integers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

open Spectrum Grouped
def first : Fin 17 → Fin 28 := ![6,15,1,17,2,8,13,18,3,9,14,19,4,10,20,5,11]
def last : Fin 17 → Fin 28 := ![22,22,23,23,24,24,24,24,25,25,25,25,26,26,26,27,27]
def base : Fin 17 → ℝ := ![r6.value,
  r15.value,
  r1.value,
  r17.value,
  r2.value,
  r8.value,
  r13.value,
  r18.value,
  r3.value,
  r9.value,
  r14.value,
  r19.value,
  r4.value,
  r10.value,
  r20.value,
  r5.value,
  r11.value]

def balance {R : Type} [Ring R] (y : Fin 28 → R) :=
  y 16 + 3*y 21 + y 22 + y 23 + y 25 + 2*y 26 + y 27 -
    (5*y 0 + 3*y 7 + y 12 + y 24)

set_option maxHeartbeats 1400000 in
theorem account (y : Fin 28 → ℝ) :
    2*(∑ i, (levels i - 5/2) * y i) = balance y +
      ∑ j, (2*base j-5)*(y (first j)-y (last j)) := by
  simp only [levels,base,balance,first,last,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_succ,Matrix.cons_val_zero]
  linear_combination (norm := ring!) 2*y 22*roots0.2.1 + 2*y 23*roots1.2.1 + 2*y 24*roots2.2.1 +
    2*y 25*roots3.2.1 + 2*y 26*roots4.2.1 + 2*y 27*roots5.2.1

variable {n : ℕ}
def slot (y : Store n) (i : Fin 28) := ((y i).val : ℤ)
def digit (y : Store n) (j : Fin 17) := slot y (first j) - slot y (last j)
def units (y : Store n) := balance (slot y)
def decode (a : ℝ) (k : ℤ) (z : Fin 17 → ℤ) :=
  (a/2)*(k + ∑ j, (2*base j-5)*(z j:ℝ))

end ClockNetwork.Compressed
