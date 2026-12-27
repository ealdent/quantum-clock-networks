import Formal.ClockThreeSymmetryGroup

/-!
All six permutations of the ports commute with simultaneous basis changes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def first (x : Three Z) := ((x.1.2,x.1.1),x.2)
def last (x : Three Z) := ((x.1.1,x.2),x.1.2)
def outer (x : Three Z) := ((x.2,x.1.2),x.1.1)

theorem permutes (f : Three Z → Three Z) (p : Function.Injective f)
    (e : ∀ (U : Mat Z) x y, parallel U (f x) (f y) = parallel U x y) :
    Invariant (relabel f) := by
  rintro _ ⟨U,_,rfl⟩
  change _ * _ = _ * _
  ext x y
  obtain ⟨z,rfl⟩ := (Finite.surjective_of_injective p) y
  rw [UnitaryAverage.row,UnitaryAverage.column p,e]

omit [Fintype Z] in
theorem turn_matrix (Z : Type) : cycle Z = relabel (@turn Z) := by
  ext i j
  by_cases h : turn i = j <;> simp [CycleProbe.cycle,relabel,h]

theorem rotating (Z : Type) [Fintype Z] : Invariant (cycle Z) := by
  rw [turn_matrix]
  apply permutes turn (Function.LeftInverse.injective
    (show Function.LeftInverse (fun x => turn (turn x)) (@turn Z) from fun x => rfl))
  intro U x y
  simp only [at_ports,turn];ring

theorem ab (Z : Type) [Fintype Z] : Invariant (relabel (@first Z)) := by
  apply permutes first (Function.LeftInverse.injective
    (show Function.LeftInverse first (@first Z) from fun x => rfl))
  intro U x y
  simp only [at_ports,first];ring

theorem bc (Z : Type) [Fintype Z] : Invariant (relabel (@last Z)) := by
  apply permutes last (Function.LeftInverse.injective
    (show Function.LeftInverse last (@last Z) from fun x => rfl))
  intro U x y
  simp only [at_ports,last];ring

theorem ac (Z : Type) [Fintype Z] : Invariant (relabel (@outer Z)) := by
  apply permutes outer (Function.LeftInverse.injective
    (show Function.LeftInverse outer (@outer Z) from fun x => rfl))
  intro U x y
  simp only [at_ports,outer];ring

theorem back (Z : Type) [Fintype Z] : Invariant (cycle Z * cycle Z) :=
  fun _ p => (rotating Z _ p).mul_right (rotating Z _ p)

end ClockNetwork.ThreeSymmetry
