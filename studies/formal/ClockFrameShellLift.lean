import Formal.ClockFrameShellEncode

/-!
A logical sharp reader lifts to a sharp physical reader on a fixed energy shell. The extension answers no outside the image.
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

def meter (V : Matrix Y X ℂ) (M : Operator X) := op (send V (mat M))

theorem lifted (V : Matrix Y X ℂ) (M : Operator X) :
    meter V M = Stationary.lift (Matrix.toLin' V) M := by
  have b : back (Matrix.toLin' V) = Matrix.toLin' V.conjTranspose := by
    apply LinearMap.ext
    intro u
    apply Apparatus.equal
    intro v
    rw [Offset.pairing]
    apply congrArg Complex.re
    change star (V.mulVec v) ⬝ᵥ u = star v ⬝ᵥ V.conjTranspose.mulVec u
    rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec]
  rw [Stationary.lift,b]
  apply LinearMap.ext
  intro x
  rw [meter,op,send,Matrix.toLin'_mul_apply,Matrix.toLin'_mul_apply,mat,
    Matrix.toLin'_toMatrix',LinearMap.comp_apply,LinearMap.comp_apply]

theorem sharp (p : Iso V) {M : Operator X} (g : Storage.Sharp M) :
    Storage.Sharp (meter V M) := by
  rw [lifted]
  refine ⟨(Stationary.lifted_effect _ (weight_eq p) (Storage.yes_effect g)).herm,?_⟩
  intro u
  simp only [Stationary.lift,LinearMap.comp_apply,Stationary.decode _ (weight_eq p),g.twice]

theorem correct (p : Iso V) (M : Operator X) (A : Mat X) :
    probability (meter V M) (send V A) = probability M A := by
  change (mat (op (send V (mat M))) * send V A).trace.re = (mat M * A).trace.re
  rw [BinarySign.matrix,product p,trace p]

def Shell (V : Matrix Y X ℂ) (E : Y → ℝ) (r : ℝ) :=
  ∀ y x, V y x ≠ 0 → E y = r

omit [Fintype Y] in
theorem confined {E : Y → ℝ} {r : ℝ} (h : Shell V E r) (A : Mat X) :
    ExchangeRead.Stationary E (send V A) := by
  intro u v t
  by_contra e
  apply t
  simp only [send,Matrix.mul_apply,Matrix.conjTranspose_apply,sum_mul]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases a : V u j = 0
  · simp [a]
  have b : V v i = 0 := Classical.byContradiction fun g => e ((h u j a).trans (h v i g).symm)
  simp [b]

theorem conserved {E : Y → ℝ} {r : ℝ} (h : Shell V E r) (M : Operator X) :
    Commute (Epoch.law E) (mat (meter V M)) := by
  rw [meter,BinarySign.matrix]
  exact Epoch.diagonal_law (confined h (mat M))

end ClockNetwork.FrameShell
