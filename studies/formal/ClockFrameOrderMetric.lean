import Formal.ClockFrameOrderSwaps

/-!
For matching pair overlaps the optimal score is an explicit function of the complex difference of the two cyclic traces.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameOrder
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}
open CycleMaximum (Matched Exact gap advantage)
variable {H J K : Mat Z}

def distance (z : ℂ) :=
  max (2*|z.re|/3) ((|z.re| + Real.sqrt 3 * |z.im|)/3)

def value (z : ℂ) := (1 + distance z)/2

theorem planar (x y : ℝ) : max |(-x-y)/3| |(-x+y)/3| = (|x|+|y|)/3 := by
  rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
  rw [max_eq_iff]
  rcases le_total 0 x with g|g <;> rcases le_total 0 y with k|k
  · rw [abs_of_nonneg g,abs_of_nonneg k,abs_of_nonpos (show -x-y ≤ 0 by linarith)]
    exact Or.inl ⟨by ring,by apply div_le_div_of_nonneg_right _ (by norm_num);rw [abs_le];constructor <;> linarith⟩
  · rw [abs_of_nonneg g,abs_of_nonpos k,abs_of_nonpos (show -x+y ≤ 0 by linarith)]
    exact Or.inr ⟨by ring,by apply div_le_div_of_nonneg_right _ (by norm_num);rw [abs_le];constructor <;> linarith⟩
  · rw [abs_of_nonpos g,abs_of_nonneg k,abs_of_nonneg (show 0 ≤ -x+y by linarith)]
    exact Or.inr ⟨by ring,by apply div_le_div_of_nonneg_right _ (by norm_num);rw [abs_le];constructor <;> linarith⟩
  rw [abs_of_nonpos g,abs_of_nonpos k,abs_of_nonneg (show 0 ≤ -x-y by linarith)]
  exact Or.inl ⟨by ring,by apply div_le_div_of_nonneg_right _ (by norm_num);rw [abs_le];constructor <;> linarith⟩

theorem change (h : State A) (g : State B) (k : State C)
    (d : State H) (e : State J) (f : State K) (z : ℂ) :
    gap (copies A B C - copies H J K) z =
      2*(z*(CycleProbe.phase A B C - CycleProbe.phase H J K)).re/3 := by
  have t (X Y W : Mat Z) :
      (channel3 Z z * copies X Y W).trace.re = CycleProbe.read z X Y W := by
    change _ = (mat (op (channel3 Z z)) * copies X Y W).trace.re
    rw [BinarySign.matrix]
  rw [CycleMaximum.gap,mul_sub,Matrix.trace_sub,Complex.sub_re,t,t,CycleProbe.chance h g k,
    CycleProbe.chance d e f,mul_sub,Complex.sub_re]
  ring

end ClockNetwork.FrameOrder
