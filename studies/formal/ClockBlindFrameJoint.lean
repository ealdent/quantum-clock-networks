import Formal.ClockLagMomentTest

/-!
Act with the same local basis change on all independent inputs. The finite tensor product preserves multiplication, adjoint and identity.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open CycleProbe (changeBasis)
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Wins)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real
variable {I X : Type} [Fintype I] [Fintype X]
variable {U V W : Mat X} {L : X → ℝ} {A B : Mat (I → X)} {M : Operator (I → Lab)}
variable {p t a : ℝ} {d : I → ℝ}

def repeatOn (I : Type) [Fintype I] (U : Mat X) := RayFrame.joint (fun _ : I => U)

local instance (priority := 2000) : DecidableEq (I → X) := fun x y => Classical.propDecidable (x=y)

theorem identity (I X : Type) [Fintype I] [Fintype X] :
    repeatOn I (1 : Mat X) = 1 := by
  ext x y
  rw [Matrix.one_apply,repeatOn,RayFrame.joint]
  by_cases a : x=y
  · subst y
    rw [if_pos rfl]
    exact Finset.prod_eq_one (fun i _ => Matrix.one_apply_eq _)
  obtain ⟨i,k⟩ := Function.ne_iff.mp a
  rw [if_neg a]
  exact Finset.prod_eq_zero (mem_univ i) (Matrix.one_apply_ne k)

theorem product (f g : I → Mat X) :
    RayFrame.joint f * RayFrame.joint g = RayFrame.joint (fun i => f i * g i) := by
  ext x y
  simp only [RayFrame.joint,Matrix.mul_apply,Fintype.prod_sum,prod_mul_distrib]

theorem mul (I : Type) [Fintype I] (U V : Mat X) :
    repeatOn I U * repeatOn I V = repeatOn I (U*V) := product _ _

omit [Fintype X] in
theorem adjoint (I : Type) [Fintype I] (U : Mat X) :
    (repeatOn I U)ᴴ = repeatOn I Uᴴ := by
  ext x y
  simp only [repeatOn,RayFrame.joint,Matrix.conjTranspose_apply,star_prod]

theorem action (U : Mat X) (f : I → Mat X) :
    changeBasis (repeatOn I U) (RayFrame.joint f) =
      RayFrame.joint (fun i => changeBasis U (f i)) := by
  rw [changeBasis,adjoint,repeatOn,repeatOn,product,product]
  rfl

theorem preserves (I : Type) [Fintype I] (w : BasisChange U) : BasisChange (repeatOn I U) := by
  rw [BasisChange,adjoint,mul,show Uᴴ*U = 1 from w,identity]

end ClockNetwork.BlindFrame
