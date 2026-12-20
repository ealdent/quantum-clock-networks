import Formal.ClockSpreadPairQuarter

/-!
A rectangular isometry preserves density matrices and all trace products, and compresses an arbitrary binary detector without changing its scores.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameShell
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open CycleProbe (Three changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
variable {V : Matrix Y X ℂ} {W : Matrix K Z ℂ} {A B U : Mat X} {T : Operator Y}
variable {F H : X → ℝ} {s t : ℝ} {i j : X}

def Iso (V : Matrix Y X ℂ) := V.conjTranspose * V = 1
def send (V : Matrix Y X ℂ) (A : Mat X) := V * A * V.conjTranspose
def pull (V : Matrix Y X ℂ) (T : Operator Y) := op (V.conjTranspose * mat T * V)

theorem product (p : Iso V) (A B : Mat X) : send V A * send V B = send V (A*B) := by
  have v (D : Matrix X Y ℂ) : V.conjTranspose * (V*D) = D := by
    rw [← Matrix.mul_assoc,show V.conjTranspose * V = 1 from p,Matrix.one_mul]
  simp only [send,Matrix.mul_assoc,v]

theorem trace (p : Iso V) (A : Mat X) : (send V A).trace = A.trace := by
  rw [send,Matrix.trace_mul_cycle,show V.conjTranspose*V=1 from p,one_mul]

theorem state (p : Iso V) (h : State A) : State (send V A) :=
  ⟨h.positive.mul_mul_conjTranspose_same V,(trace p _).trans h.normalized⟩

theorem weight_eq (p : Iso V) (x : X → ℂ) :
    weight (Matrix.toLin' V x) = weight x := by
  apply Complex.ofReal_injective
  rw [← dot_self,← dot_self]
  change star (V.mulVec x) ⬝ᵥ (V.mulVec x) = star x ⬝ᵥ x
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    show V.conjTranspose*V=1 from p,Matrix.one_mulVec]

theorem valid (p : Iso V) (g : Effect T) : Effect (pull V T) := by
  have e : pull V T = pullback (Matrix.toLin' V) T := by
    apply LinearMap.ext
    intro x
    apply Apparatus.equal
    intro y
    rw [pull_form]
    apply congrArg Complex.re
    change star y ⬝ᵥ ((V.conjTranspose * mat T * V).mulVec x) =
      star (V.mulVec y) ⬝ᵥ T (V.mulVec x)
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,mat,LinearMap.toMatrix'_mulVec]
  rw [e]
  exact pulled_effect _ _ (weight_eq p) g

theorem probability_eq (V : Matrix Y X ℂ) (T : Operator Y) (A : Mat X) :
    probability T (send V A) = probability (pull V T) A := by
  change (mat T * (V * A * V.conjTranspose)).trace.re =
    (mat (op (V.conjTranspose * mat T * V)) * A).trace.re
  rw [BinarySign.matrix,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc V.conjTranspose (mat T)]

end ClockNetwork.FrameShell
