import Formal.ClockCycleMaximumPayoff

/-!
For three possible outcomes the total positive difference equals the largest absolute difference. A binary sector or its complement implements this decision.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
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

variable {z : ℂ}

theorem three {x y z : ℝ} (e : x+y+z=0) :
    max x 0 + max y 0 + max z 0 = max |x| (max |y| |z|) := by
  rw [max_def x 0,max_def y 0,max_def z 0]
  split_ifs <;> apply le_antisymm <;>
    simp only [abs_eq_max_neg,max_le_iff,le_max_iff,or_assoc] <;>
    (repeat' first | apply And.intro | left; linarith | right | linarith)

theorem size (h : Matched D) :
    advantage D = max |gap D 1| (max |gap D omega| |gap D (conj omega)|) :=
  three (gaps h)

theorem choose (h : Matched D) : ∃ z, IsRoot3 z ∧ |gap D z| = advantage D := by
  rw [size h]
  rcases le_total (max |gap D omega| |gap D (conj omega)|) |gap D 1| with p|p
  · exact ⟨1,CycleProbe.plain,(max_eq_left p).symm⟩
  rw [max_eq_right p]
  rcases le_total |gap D (conj omega)| |gap D omega| with q|q
  · exact ⟨omega,CycleProbe.primitive,(max_eq_left q).symm⟩
  exact ⟨_,CycleProbe.other,(max_eq_right q).symm⟩

def chooseYes (D : Mat (Three Z)) (z : ℂ) :=
  if 0 ≤ gap D z then channel3 Z z else 1 - channel3 Z z

theorem sharp (D : Mat (Three Z)) (p : IsRoot3 z) : Storage.Sharp (op (chooseYes D z)) := by
  rw [chooseYes]
  split
  · exact CycleProbe.sharp Z p
  apply CycleProbe.projection (Matrix.isHermitian_one.sub (CycleProbe.symmetric Z z))
  rw [sub_mul,one_mul,mul_sub,mul_one,CycleProbe.projects Z p,sub_self,sub_zero]

theorem legal (D : Mat (Three Z)) (z : ℂ) (F : Z → ℝ) :
    Commute (Epoch.law (CycleProbe.total F)) (chooseYes D z) := by
  have t := CycleProbe.legal F z
  rw [CycleProbe.test,BinarySign.matrix] at t
  rw [chooseYes]
  split
  · exact t
  exact (Commute.one_right _).sub_right t

theorem invariant (D : Mat (Three Z)) (z : ℂ) : Invariant (chooseYes D z) := by
  intro M p
  have c := ThreeSymmetry.rotating Z M p
  have t : Commute M (channel3 Z z) :=
    (((Commute.one_right _).add_right (c.smul_right _)).add_right
      ((c.mul_right c).smul_right _)).smul_right _
  rw [chooseYes]
  split
  · exact t
  exact (Commute.one_right _).sub_right t

end ClockNetwork.CycleMaximum
