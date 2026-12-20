import Formal.ClockCycleMaximumFlip

/-!
Compress the averaged detector to a cycle sector. A diagonal site with no swap contribution forces its scalar response into the unit interval.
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

theorem compress (r : IsRoot3 z) (Z : Type) [Fintype Z] (a b c u v w : ℂ) :
    channel3 Z z * ThreeSymmetry.form Z a b c u v w * channel3 Z z =
      response a b c z • channel3 Z z + channel3 Z z * flips Z u v w * channel3 Z z := by
  rw [split,mul_add,add_mul,mul_assoc _ (radial _ _ _ _),acts r,
    Matrix.mul_smul,CycleProbe.projects Z r]

theorem sparse (x : Three Z) (z : ℂ) (p : turn x ≠ x) :
    channel3 Z z x x = (3:ℂ)⁻¹ := by
  have q : turn (turn x) ≠ x := by
    intro e
    exact p (congrArg turn e).symm
  simp [channel3,CycleProbe.twice,CycleProbe.cycle,p,q]

theorem interval (r : IsRoot3 z) (g : Valid (ThreeSymmetry.form Z a b c u v w))
    (p : turn x ≠ x) (q : (channel3 Z z * flips Z u v w * channel3 Z z) x x = 0) :
    (response a b c z).re ∈ Set.Icc (0:ℝ) 1 := by
  have t := diagonal g (CycleProbe.symmetric Z z) (CycleProbe.projects Z r) x
  rw [compress r,Matrix.add_apply,q,add_zero,Matrix.smul_apply,smul_eq_mul,sparse x z p] at t
  norm_num [Complex.inv_re,Complex.inv_im,Complex.mul_re] at t
  constructor <;> linarith [t.1,t.2]

theorem nonreal (r : IsRoot3 z) (h : z ≠ 1)
    (g : Valid (ThreeSymmetry.form Z a b c u v w)) (n : i ≠ j) :
    (response a b c z).re ∈ Set.Icc (0:ℝ) 1 := by
  apply interval (x:=((i,i),j)) r g
  · simp [turn,n.symm]
  rw [no_block r h];rfl

theorem real (g : Valid (ThreeSymmetry.form Z a b c u v w)) (p : i ≠ j)
    (q : i ≠ k) (r : j ≠ k) : (response a b c 1).re ∈ Set.Icc (0:ℝ) 1 := by
  apply interval (x:=((i,j),k)) CycleProbe.plain g
  · simp [turn,q.symm]
  rw [central,flips,add_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul]
  simp only [Matrix.add_apply,Matrix.smul_apply,UnitaryAverage.row]
  simp [channel3,CycleProbe.twice,CycleProbe.cycle,ThreeSymmetry.first,
    ThreeSymmetry.last,ThreeSymmetry.outer,turn,p,q,r,p.symm,q.symm,r.symm]

end ClockNetwork.CycleMaximum
