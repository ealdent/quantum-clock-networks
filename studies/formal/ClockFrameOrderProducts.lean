import Formal.ClockFrameOrderMetric

/-!
For two products of three density matrices, matching all pair overlaps leaves just the complex difference of cyclic traces.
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

theorem geometry (z : ℂ) :
    max |2 * (1*z).re/3|
      (max |2 * (omega*z).re/3| |2 * (conj omega*z).re/3|) = distance z := by
  have t : 2 * (omega*z).re/3 = (-z.re - Real.sqrt 3*z.im)/3 := by
    rw [CycleProbe.omega,Complex.mul_re];dsimp;ring
  have q : 2 * (conj omega*z).re/3 = (-z.re + Real.sqrt 3*z.im)/3 := by
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im,CycleProbe.omega];dsimp;ring
  rw [t,q,planar,abs_mul (Real.sqrt 3),abs_of_nonneg (Real.sqrt_nonneg _),one_mul,
    abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3)]
  rfl

theorem products (h : State A) (g : State B) (k : State C)
    (d : State H) (e : State J) (f : State K)
    (l : (A*B).trace = (H*J).trace) (m : (B*C).trace = (J*K).trace)
    (n : (A*C).trace = (H*K).trace) :
    Exact (copies A B C) (copies H J K)
      (value (CycleProbe.phase A B C - CycleProbe.phase H J K)) := by
  have p := matched h g k d e f l m n
  have u := CycleMaximum.optimum p
  simp only [CycleMaximum.size p,change h g k d e f,geometry] at u
  exact u

theorem real_axis (t : ℝ) : value (t:ℂ) = 1/2 + |t|/3 := by
  rw [value,distance,Complex.ofReal_re,Complex.ofReal_im,abs_zero,mul_zero,add_zero,
    max_eq_left (by linarith [abs_nonneg t])]
  ring

theorem imaginary_axis (z : ℂ) :
    value (z - conj z) = 1/2 + |z.im|/Real.sqrt 3 := by
  have t : 0 < Real.sqrt 3 := by positivity
  rw [value,distance,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    sub_self,abs_zero,mul_zero,zero_div,zero_add,sub_neg_eq_add,← two_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),max_eq_right (by positivity)]
  field_simp
  linear_combination 2 * |z.im| * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

end ClockNetwork.FrameOrder
