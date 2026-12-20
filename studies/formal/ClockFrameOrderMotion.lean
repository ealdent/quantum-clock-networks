import Formal.ClockFrameOrderCalendar

/-!
A common translation is a change of basis on each sample. Pairwise overlaps are even in the lag and cyclic traces conjugate when both increments change sign.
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

def evolution (F : Z → ℝ) (t : ℝ) := Matrix.diagonal (ExchangeRead.phase F t)

theorem unit (F : Z → ℝ) (t : ℝ) : BasisChange (evolution F t) := by
  rw [BasisChange,evolution,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext i
  simpa only [Pi.star_apply,Complex.star_def,mul_comm] using unit_cancel (Epoch.unit F t) i

theorem moved (F : Z → ℝ) (A : Mat Z) (t : ℝ) :
    changeBasis (evolution F t) A = shifted F A t := by
  ext i j
  rw [changeBasis,evolution,Matrix.diagonal_conjTranspose,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rfl

theorem prepared (h : State A) (F : Z → ℝ) (t : ℝ) : State (shifted F A t) :=
  ExchangeRead.rotate_state h (Epoch.unit F t)

theorem together (F : Z → ℝ) (A B : Mat Z) (t : ℝ) :
    (shifted F A t * shifted F B t).trace = (A*B).trace := by
  have p : changeBasis (evolution F t) 1 = 1 := by
    rw [changeBasis,mul_one]
    exact Matrix.mul_eq_one_comm.mp (unit F t)
  have q := CycleProbe.invariant (unit F t) A B 1
  rwa [p,moved,moved,CycleProbe.phase,CycleProbe.phase,mul_one,mul_one] at q

theorem lag (F : Z → ℝ) (A : Mat Z) (s t : ℝ) :
    (shifted F A t * shifted F A (t+s)).trace = (A * shifted F A s).trace := by
  simpa only [Epoch.compose,add_comm s t] using together F A (shifted F A s) t

theorem even (F : Z → ℝ) (A : Mat Z) (s : ℝ) :
    (A * shifted F A (-s)).trace = (A * shifted F A s).trace := by
  rw [← lag F A s (-s),neg_add_cancel,ExchangeLimit.zero,Matrix.trace_mul_comm]

def mark (F : Z → ℝ) (A : Mat Z) (s : ℝ) :=
  CycleProbe.phase A (shifted F A s) (shifted F A (2*s))

theorem opposite (h : State A) (F : Z → ℝ) (s : ℝ) :
    mark F A (-s) = conj (mark F A s) := by
  have p := CycleProbe.invariant (unit F (-2*s)) (shifted F A (2*s)) (shifted F A s) A
  rw [moved,moved,moved,Epoch.compose,Epoch.compose,show 2*s + -2*s = 0 by ring,
    ExchangeLimit.zero,show s + -2*s = -s by ring,show -2*s = 2*(-s) by ring] at p
  exact p.trans (CycleProbe.reverse h.positive.isHermitian (prepared h F s).positive.isHermitian
    (prepared h F (2*s)).positive.isHermitian)

end ClockNetwork.FrameOrder
