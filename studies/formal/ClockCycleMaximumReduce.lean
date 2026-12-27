import Formal.ClockCycleMaximumAverage

/-!
The observer chooses one effect. Some common input frame scores at most its invariant average, which remains bounded between zero and one on every state.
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
open CycleProbe (Root omega sector)
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

theorem exchange (A B U : Mat Z) :
    (changeBasis U A * B).trace = (A * changeBasis U.conjTranspose B).trace := by
  rw [changeBasis,changeBasis,Matrix.conjTranspose_conjTranspose,mul_assoc (U*A),
    mul_assoc U,Matrix.trace_mul_comm U]
  simp only [mul_assoc]

theorem dual (p : BasisChange U) : BasisChange U.conjTranspose := by
  rw [BasisChange,Matrix.conjTranspose_conjTranspose,Matrix.mul_eq_one_comm]
  exact p

omit [Fintype Z] in
theorem reverse (U : Mat Z) : (parallel U).conjTranspose = parallel U.conjTranspose := by
  simp only [parallel,copies,Matrix.conjTranspose_kronecker]

theorem reduce {T : Operator (Three Z)} (h : Effect T) (D : Mat (Three Z)) :
    ∃ R, Invariant R ∧ Valid R ∧
      ∃ U : Mat Z, BasisChange U ∧
        probability T (changeBasis (parallel U) D) ≤ (R*D).trace.re := by
  have p := ThreeSymmetry.actions Z
  obtain ⟨R,m,q⟩ := UnitaryAverage.exists_fixed p (mat T)
  obtain ⟨_,⟨U,r,rfl⟩,t⟩ := UnitaryAverage.actual m (ThreeSymmetry.compact Z) p (op D)
  refine ⟨R,q,allowed p m h,U.conjTranspose,dual r,?_⟩
  rw [testValue,testValue,exchange,reverse] at t
  exact t

theorem level (A : Mat Z) (x : Z) :
    (A * DateEdges.level x).trace = A x x := by
  simp [Matrix.trace,DateEdges.level,Matrix.mul_diagonal]

theorem diagonal (p : Valid M) (q : A.IsHermitian) (l : A*A=A) (x : Z) :
    ((A*M*A) x x).re ∈ Set.Icc (0:ℝ) (A x x).re := by
  have t := p _ ((DateEdges.state_level x).positive.mul_mul_conjTranspose_same A)
  rw [q.eq,Matrix.trace_mul_cycle A,l,level,← mul_assoc M,Matrix.trace_mul_cycle,
    ← mul_assoc,level] at t
  exact t

end ClockNetwork.CycleMaximum
