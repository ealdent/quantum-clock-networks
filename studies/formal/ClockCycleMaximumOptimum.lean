import Formal.ClockCycleMaximumChoice

/-!
Exact equal-prior minimax discrimination for any two three-port preparations with matching transposition averages, including correlated states.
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

theorem attains (h : Matched D) (z : ℂ) (p : BasisChange U) :
    probability (op (chooseYes D z)) (changeBasis (parallel U) D) = |gap D z| := by
  change (mat (op (chooseYes D z)) * _).trace.re = _
  rw [BinarySign.matrix,UnitaryAverage.unchanged (invariant D z) (ThreeSymmetry.actions Z)
    ⟨U,p,rfl⟩,chooseYes]
  split
  next e => exact (abs_of_nonneg e).symm
  next e =>
    rw [sub_mul,one_mul,Matrix.trace_sub,h.zero,zero_sub,Complex.neg_re,abs_of_neg (lt_of_not_ge e)]
    rfl

theorem adverse (h : Matched D) {T : Operator (Three Z)} (g : Effect T) :
    ∃ U : Mat Z, BasisChange U ∧
    probability T (changeBasis (parallel U) D) ≤ advantage D := by
  obtain ⟨R,q,v,U,p,t⟩ := reduce g D
  exact ⟨U,p,t.trans (upper h q v)⟩

def contest (T : Operator (Three Z)) (A B : Mat (Three Z)) (U : Mat Z) :=
  (probability T (changeBasis (parallel U) A) + 1 -
    probability T (changeBasis (parallel U) B))/2

theorem value (T : Operator (Three Z)) (A B : Mat (Three Z)) (U : Mat Z) :
    contest T A B U = (1 + probability T (changeBasis (parallel U) (A-B)))/2 := by
  rw [contest,UnitaryAverage.linear]
  ring

def Exact (A B : Mat (Three Z)) (s : ℝ) :=
  (∃ T, Storage.Sharp T ∧
    (∀ F, Commute (Epoch.law (CycleProbe.total F)) (mat T)) ∧
    ∀ U : Mat Z, BasisChange U → contest T A B U = s) ∧
  ∀ T, Effect T → ∃ U : Mat Z, BasisChange U ∧ contest T A B U ≤ s

theorem optimum (h : Matched (D-R)) :
    Exact D R ((1 + advantage (D-R))/2) := by
  obtain ⟨z,p,t⟩ := choose h
  refine ⟨⟨op (chooseYes (D-R) z),sharp _ p,?_,?_⟩,?_⟩
  · intro F
    rw [BinarySign.matrix]
    exact legal _ _ _
  · intro U u
    rw [value,attains h z u,t]
  intro T g
  obtain ⟨U,q,v⟩ := adverse h g
  exact ⟨U,q,by rw [value];linarith⟩

end ClockNetwork.CycleMaximum
