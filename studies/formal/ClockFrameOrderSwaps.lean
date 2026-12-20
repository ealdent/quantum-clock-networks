import Formal.ClockCycleMaximumOptimum

/-!
Each transposition measures a pairwise overlap of independent samples. No commutation of the individual density matrices is needed.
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

theorem ab (A B C : Mat Z) :
    (relabel first * copies A B C).trace = (B*A).trace * C.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Three,Fintype.sum_prod_type,UnitaryAverage.row,
    ThreeSymmetry.first,copies,Matrix.kroneckerMap_apply]
  simp only [Matrix.mul_apply,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bc (A B C : Mat Z) :
    (relabel last * copies A B C).trace = A.trace * (C*B).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Three,Fintype.sum_prod_type,UnitaryAverage.row,
    ThreeSymmetry.last,copies,Matrix.kroneckerMap_apply]
  simp only [Matrix.mul_apply,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem ac (A B C : Mat Z) :
    (relabel outer * copies A B C).trace = B.trace * (C*A).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Three,Fintype.sum_prod_type,UnitaryAverage.row,
    ThreeSymmetry.outer,copies,Matrix.kroneckerMap_apply]
  simp only [Matrix.mul_apply,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem matched (h : State A) (g : State B) (k : State C)
    (d : State H) (e : State J) (f : State K)
    (l : (A*B).trace = (H*J).trace) (m : (B*C).trace = (J*K).trace)
    (n : (A*C).trace = (H*K).trace) :
    Matched (copies A B C - copies H J K) := by
  have p := CycleProbe.state h g k
  have q := CycleProbe.state d e f
  refine ⟨p.positive.isHermitian.sub q.positive.isHermitian,?_,?_,?_,?_⟩
  · rw [Matrix.trace_sub,p.normalized,q.normalized,sub_self]
  · rw [mul_sub,Matrix.trace_sub,ab,ab,k.normalized,f.normalized,
      Matrix.trace_mul_comm B A,Matrix.trace_mul_comm J H,l,sub_self]
  · rw [mul_sub,Matrix.trace_sub,bc,bc,h.normalized,d.normalized,
      Matrix.trace_mul_comm C B,Matrix.trace_mul_comm K J,m,sub_self]
  · rw [mul_sub,Matrix.trace_sub,ac,ac,g.normalized,e.normalized,
      Matrix.trace_mul_comm C A,Matrix.trace_mul_comm K H,n,sub_self]

end ClockNetwork.FrameOrder
