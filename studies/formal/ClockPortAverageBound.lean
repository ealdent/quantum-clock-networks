import Formal.ClockPortAverageObservable

/-!
Every guaranteed score is bounded by the identity component of one contracted vector. The original entries are exactly the differences of the closed permutation products.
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

def input (F G : I → X → ℂ) := transform (tensor F) (tensor G) (tensor F) (tensor G)
def output (F G : I → X → ℂ) (R : Mat (I → X)) :=
  transform (tensor F) (tensor G) (R *ᵥ tensor F) (R *ᵥ tensor G)

theorem loops (p : Equiv.Perm I) (F G : I → X → ℂ) :
    input F G p = loopValue p F - loopValue p G := by
  rw [input,transform,product,product,tensor_dot,tensor_dot]
  rfl

theorem centered (M : Operator (I → X)) (v : (I → X) → ℂ) :
    (dot v (mat (reflect M) *ᵥ v)).re = mean M v + mean M v - weight v := by
  change (dot v (op (mat (reflect M)) v)).re = _
  rw [BinarySign.recover,reflect,LinearMap.sub_apply,LinearMap.add_apply,
      Module.End.one_apply,dot_sub_r,dot_add_r,dot_self,Complex.sub_re,Complex.add_re,
      Complex.ofReal_re,mean]

theorem difference (M : Operator (I → X)) (f : Normal F) (g : Normal G) :
    RayFrame.chance M F G 1 =
      1/2 + (output F G (mat (reflect M)) 1).re/4 := by
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,RayFrame.combine,
      RayFrame.combine,prob_ray,prob_ray,output,transform,unchanged,unchanged,
      Complex.sub_re,centered,centered,tensor_weight f,tensor_weight g]
  simp only [Matrix.one_mulVec]
  ring

theorem adverse (f : Normal F) (g : Normal G) (h : Effect T) :
    ∃ (R : Mat (I → X)) (U : Mat X), Observable R ∧ BasisChange U ∧
      RayFrame.chance T F G U ≤ 1/2 + (output F G R 1).re/4 := by
  obtain ⟨D,p,k,U,u,s⟩ := bound F G T h
  exact ⟨_,U,observable p k,u,s.trans_eq (difference _ f g)⟩

end ClockNetwork.PortAverage
