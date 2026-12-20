import Formal.ClockFiveDatesBenchmark
import Formal.ClockParityReadMean
import Formal.ClockDateRiskInvariant
import Formal.ClockReturnTwistResult

/-!
Collective unitaries and arbitrary tensor powers for finitely many labelled systems. All indices are retained, including repeated basis labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}

def power (I : Type) [Fintype I] (A : Mat X) := RayFrame.joint (fun _ : I => A)

theorem apply (I : Type) [Fintype I] (A : Mat X) (F : I → X → ℂ) :
    power I A *ᵥ tensor F = tensor (fun i => A *ᵥ F i) := by
  funext x
  simp only [power,RayFrame.joint,tensor,Matrix.mulVec,dotProduct,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => A (x i) y * F i y)).symm

theorem mult (I : Type) [Fintype I] (A B : Mat X) :
    power I (A*B) = power I A * power I B := by
  ext x y
  simp only [power,RayFrame.joint,Matrix.mul_apply,← prod_mul_distrib]
  exact Fintype.prod_sum (fun i z => A (x i) z * B z (y i))

omit [Fintype X] in
theorem adjoint (I : Type) [Fintype I] (A : Mat X) :
    power I Aᴴ = (power I A)ᴴ := by
  ext x y
  simp only [power,RayFrame.joint,Matrix.conjTranspose_apply,Complex.star_def,map_prod]

def diag (f : X → ℂ) := Matrix.diagonal f

omit [Fintype X] in
theorem diagonal (I : Type) [Fintype I] (f : X → ℂ) :
    power I (diag f) = diag (tensor (fun _ : I => f)) := by
  ext x y
  by_cases h : x=y
  · subst y
    simp [power,diag,RayFrame.joint,tensor]
  obtain ⟨i,e⟩ := Function.ne_iff.mp h
  rw [power,RayFrame.joint,diag,diag,Matrix.diagonal_apply_ne _ h]
  exact prod_eq_zero (mem_univ i) (Matrix.diagonal_apply_ne _ e)

theorem identity (X I : Type) [Fintype X] [Fintype I] : power I (1 : Mat X) = 1 := by
  have k : ∀ (Z : Type) [Fintype Z], diag (fun _ : Z => (1:ℂ)) = 1 := by
    intros
    ext i j
    rw [Matrix.one_apply]
    by_cases e : i=j <;> simp [diag,e]
  rw [← k X,diagonal]
  have e : tensor (fun (_ : I) (_ : X) => (1:ℂ)) = fun _ => (1:ℂ) := by
    funext i; simp [tensor]
  rw [e]
  exact k (I → X)

end ClockNetwork.PortAverage
