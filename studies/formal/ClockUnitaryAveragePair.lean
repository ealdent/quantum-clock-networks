import Formal.ClockUnitaryAverageAttainment
import Formal.ClockUnitaryAverageReversal

/-!
Two independent samples of arbitrary known density matrices in a completely unknown shared basis. The optimal worst-basis success for recovering their order is exactly one half.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}
open scoped Kronecker
variable {Y : Type} [Fintype Y]

def pairScore (T : Operator (Z × Z)) (A B : Mat Z) :=
  (probability T (A ⊗ₖ B) + 1 - probability T (B ⊗ₖ A)) / 2

theorem linear (T : Operator Z) (U A B : Mat Z) :
    probability T (changeBasis U (A-B)) =
      probability T (changeBasis U A) - probability T (changeBasis U B) := by
  rw [changeBasis,mul_sub,sub_mul,probability,mul_sub,Matrix.trace_sub,Complex.sub_re]
  rfl

theorem obstruction (T : Operator (Z × Z)) (A B : Mat Z) :
    ∃ U : Mat Z, BasisChange U ∧
      pairScore T (changeBasis U A) (changeBasis U B) ≤ 1/2 := by
  obtain ⟨_,⟨U,h,rfl⟩,t⟩ := actual (erased A B) (pair_compact Z) (pair_group Z) T
  rw [linear,tensor_change,tensor_change] at t
  have e : probability T 0 = 0 := by simp [probability]
  rw [e] at t
  exact ⟨U,h,by unfold pairScore;linarith⟩

def blind (Z : Type) [Fintype Z] := op (0 : Mat Z)

theorem baseline (Z : Type) [Fintype Z] :
    Storage.Sharp (blind Z) ∧ ∀ H : Mat Z, Commute H (mat (blind Z)) := by
  refine ⟨CycleProbe.projection Matrix.isHermitian_zero (zero_mul _),fun H => ?_⟩
  rw [blind,BinarySign.matrix]
  exact Commute.zero_right _

theorem half (A B : Mat Z) : pairScore (blind (Z × Z)) A B = 1/2 := by
  have e {X : Type} [Fintype X] (D : Mat X) : probability (blind X) D = 0 := by
    rw [probability,blind,op,LinearMap.toMatrix'_toLin',zero_mul,Matrix.trace_zero,
      Complex.zero_re]
  rw [pairScore,e,e,zero_add,sub_zero]

end ClockNetwork.UnitaryAverage
