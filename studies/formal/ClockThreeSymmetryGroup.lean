import Formal.ClockUnitaryAveragePair

/-!
The same unknown unitary acts on all three ports. The full set of allowed transformations is compact.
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

def parallel (U : Mat Z) := copies U U U

def group (Z : Type) [Fintype Z] : Set (Mat (Three Z)) :=
  {R | ∃ U : Mat Z, BasisChange U ∧ R = parallel U}

omit [Fintype Z] in
theorem at_ports (U : Mat Z) (x y : Three Z) :
    parallel U x y = U x.1.1 y.1.1 * U x.1.2 y.1.2 * U x.2 y.2 := rfl

theorem changes (U A B C : Mat Z) :
    changeBasis (parallel U) (copies A B C) =
      copies (changeBasis U A) (changeBasis U B) (changeBasis U C) := by
  rw [parallel,copies,copies,UnitaryAverage.tensor_change,UnitaryAverage.tensor_change];rfl

theorem actions (Z : Type) [Fintype Z] : Actions (group Z) where
  id := by
    refine ⟨1,UnitaryAverage.identity Z,?_⟩
    change UnitaryAverage.eye ((Z × Z) × Z) = _
    rw [UnitaryAverage.both,UnitaryAverage.both];rfl
  mul := by
    rintro _ ⟨U,h,rfl⟩ _ ⟨V,g,rfl⟩
    refine ⟨U*V,UnitaryAverage.compose h g,?_⟩
    simp only [parallel,copies,Matrix.mul_kronecker_mul]
  preserves := by
    rintro _ ⟨U,h,rfl⟩
    exact UnitaryAverage.tensor (UnitaryAverage.tensor h h) h

theorem compact (Z : Type) [Fintype Z] : IsCompact (group Z) := by
  have k : group Z = parallel '' {U : Mat Z | BasisChange U} := by
    ext R
    simp [group,eq_comm]
  rw [k]
  exact (UnitaryAverage.bases Z).image (UnitaryAverage.kron
    (UnitaryAverage.kron continuous_id continuous_id) continuous_id)

def Invariant (R : Mat (Three Z)) := Fixed (group Z) R

theorem means (h : Invariant R) (u : BasisChange U) : Commute (parallel U) R :=
  h _ ⟨U,u,rfl⟩

end ClockNetwork.ThreeSymmetry
