import Formal.ClockFrameOrderMotion

/-!
The endpoints at equal signed increments give the same three pairwise overlaps under either sign. The imaginary cyclic trace is therefore an exact order criterion.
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
open ExchangeRead (shifted)
variable {t s : ℝ}

def start (F : Z → ℝ) (A : Mat Z) (s : ℝ) :=
  copies A (shifted F A s) (shifted F A (2*s))

def run (F : Z → ℝ) (A : Mat Z) (s t : ℝ) :=
  copies (shifted F A t) (shifted F A (t+s)) (shifted F A (t+2*s))

def success (F : Z → ℝ) (A : Mat Z) (s : ℝ) :=
  1/2 + |(mark F A s).im|/Real.sqrt 3

theorem ready (h : State A) (F : Z → ℝ) (s t : ℝ) : State (run F A s t) :=
  CycleProbe.state (prepared h F _) (prepared h F _) (prepared h F _)

omit [Fintype Z] in
theorem stationary (g : ExchangeRead.Stationary F A) (H : Z → ℝ) (s t : ℝ) :
    ExchangeRead.Stationary (CycleProbe.total F) (run H A s t) :=
  CycleProbe.steady (ExchangeRead.fixed_rotate g _) (ExchangeRead.fixed_rotate g _)
    (ExchangeRead.fixed_rotate g _)

theorem at_zero (h : State A) (F : Z → ℝ) (s : ℝ) :
    Exact (start F A s) (start F A (-s)) (success F A s) := by
  have a (t : ℝ) :
      (shifted F A t * shifted F A (2*t)).trace = (A * shifted F A t).trace := by
    rw [two_mul,lag]
  have p := products h (prepared h F s) (prepared h F (2*s))
    h (prepared h F (-s)) (prepared h F (2*(-s))) (even F A s).symm
    (by rw [a,a,even]) (by rw [mul_neg,even])
  change Exact _ _ (value (mark F A s - mark F A (-s))) at p
  rw [opposite h,imaginary_axis] at p
  exact p

theorem place (F : Z → ℝ) (A : Mat Z) (s t : ℝ) :
    changeBasis (parallel (evolution F t)) (start F A s) = run F A s t := by
  rw [start,ThreeSymmetry.changes,moved,moved,moved,Epoch.compose,Epoch.compose,run,
    add_comm t s,add_comm t (2*s)]

theorem sequence (F : Z → ℝ) (A U : Mat Z) (s t : ℝ) :
    changeBasis (parallel U) (run F A s t) =
      changeBasis (parallel (U * evolution F t)) (start F A s) := by
  have p : parallel (U * evolution F t) = parallel U * parallel (evolution F t) := by
    simp only [parallel,copies,Matrix.mul_kronecker_mul]
  rw [← place,p]
  simp only [changeBasis,Matrix.conjTranspose_mul,mul_assoc]

end ClockNetwork.FrameOrder
