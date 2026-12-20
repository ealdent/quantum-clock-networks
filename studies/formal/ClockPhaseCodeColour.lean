import Formal.ClockPhaseCodeAlign
import Formal.ClockArithmeticClock

/-!
The integer code consists of all residues modulo 28, lifted to
−11 through 16. It leaves the five ordinary integers unchanged
and matches each of the six Vieta sums exactly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCode
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Arithmetic Storage Density
open scoped ComplexConjugate

def code : Fin 28 → ℤ :=
  ![0,-10,-6,-4,-8,-9,-11,1,-5,-3,-7,7,2,-2,-1,5,3,6,9,8,11,4,14,12,16,13,15,10]

def tone (j : Fin 28) : ℝ := code j

set_option maxHeartbeats 1300000 in
theorem separated : ∀ i j, i ≠ j → code i ≠ code j ∧ |code i - code j| < 28 := by
  decide

theorem traces :
    (∑ j, (tone ∘ idx0) j) = ((8:ℤ):ℝ) ∧
    (∑ j, (tone ∘ idx1) j) = ((8:ℤ):ℝ) ∧
    (∑ j, (tone ∘ idx2) j) = ((12:ℤ):ℝ) ∧
    (∑ j, (tone ∘ idx3) j) = ((13:ℤ):ℝ) ∧
    (∑ j, (tone ∘ idx4) j) = ((11:ℤ):ℝ) ∧
    (∑ j, (tone ∘ idx5) j) = ((8:ℤ):ℝ) := by
  simp only [tone,Function.comp_apply,← Int.cast_sum,Int.cast_inj]
  decide

def ordinary (z : Fin 28 → ℤ) := z 7 + 2*z 12 + 3*z 16 + 4*z 21

set_option maxHeartbeats 2200000 in
theorem blocks (x : Fin 28 → ℝ) (z : Fin 28 → ℤ)
    (u : x 0 = 0) (v : x 7 = 1) (w : x 12 = 2) (l : x 16 = 3) (m : x 21 = 4) :
    (∑ j, (z j:ℝ) * x j) =
      blend (x ∘ idx0) (z ∘ idx0) + blend (x ∘ idx3) (z ∘ idx3) +
      blend (x ∘ idx5) (z ∘ idx5) + blend (x ∘ idx1) (z ∘ idx1) +
      blend (x ∘ idx2) (z ∘ idx2) + blend (x ∘ idx4) (z ∘ idx4) + (ordinary z:ℝ) := by
  norm_num [blend,ordinary,idx0,idx1,idx2,idx3,idx4,idx5,
    Compressed.row0,Compressed.row1,Compressed.row2,Compressed.row3,Compressed.row4,Compressed.row5,
    Fin.sum_univ_succ,u]
  linear_combination (norm := ring!) (z 7:ℝ)*v + (z 12:ℝ)*w + (z 16:ℝ)*l + (z 21:ℝ)*m

end ClockNetwork.PhaseCode
