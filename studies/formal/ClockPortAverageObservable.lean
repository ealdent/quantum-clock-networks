import Formal.ClockPortAverageTransform

/-!
The centered Helstrom effect is a self-adjoint contraction with eigenvalues in {-1,0,1}. This preserves the collective symmetries, including a degenerate zero eigenspace.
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
variable {r s u v : (I → X) → ℂ} {p q : Equiv.Perm I}

def reflect (A : Operator X) := A + A - 1

theorem cube {A : Operator X} {J : Type} [Fintype J] [DecidableEq J] (B : Reservoir.Basis A J) :
    reflect (BinarySign.test B) * reflect (BinarySign.test B) * reflect (BinarySign.test B) =
    reflect (BinarySign.test B) := by
  apply BinarySign.ext B
  intro j
  let c := (BinarySign.value (B.energy j) : ℂ)
  have e : reflect (BinarySign.test B) (B.vec j) = (c+c-1) • B.vec j := by
    rw [reflect,LinearMap.sub_apply,LinearMap.add_apply,Module.End.one_apply,
        BinarySign.acts B (B.eigen j),sub_smul,add_smul,one_smul]
  have v : (c+c-1)*((c+c-1)*(c+c-1))=c+c-1 := by
    unfold c BinarySign.value
    split_ifs <;> norm_num
  rw [Module.End.mul_apply,Module.End.mul_apply,e,map_smul,e,map_smul,map_smul,e,
    smul_smul,smul_smul]
  first | rw [v] | rw [mul_assoc,v]

theorem observable (h : R.IsHermitian) (k : Fixed (group X I) R) :
    Observable (mat (reflect (BinarySign.choice h))) := by
  have a := (BatchRead.positive (BinarySign.optimal h).1).1
  have m : mat (reflect (BinarySign.choice h)) =
      mat (BinarySign.choice h) + mat (BinarySign.choice h) - 1 := by
    rw [reflect,mat,map_sub,map_add,LinearMap.toMatrix'_one]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [m]
    intro U u
    have b := BinarySign.commutes_matrix h (k _ u)
    exact (b.add_right b).sub_right (Commute.one_right _)
  · rw [m]
    exact (a.add a).sub Matrix.isHermitian_one
  · have b := congrArg mat (cube (Reservoir.energyBasis (BinarySign.symmetric h)))
    rw [mat,LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul] at b
    exact b

end ClockNetwork.PortAverage
