import Formal.ClockFiveDatesRotations

/-!
Expand the second rotation between the two neutral projectors. This formula uses unnormalized vectors so that all trials count.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}

def entry (V : Mat X) (x y : X → ℂ) := dot x (V *ᵥ y)

theorem expand (U V : Mat X) (x : X → ℂ) :
    let y := U *ᵥ x
    let z := U *ᵥ y
    bonus U V x = (entry V x x + entry V x y + entry V x z +
      (entry V y x + entry V y y + entry V y z) +
      (entry V z x + entry V z y + entry V z z))/9 := by
  dsimp only
  rw [bonus,phase,neutral,sector,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.add_mulVec,
    Matrix.one_mulVec,map_one,one_smul,one_smul,← Matrix.mulVec_mulVec,
    Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_add,dot_scale_l,dot_scale_r]
  simp only [LateSign.dot_plus,dot_add_r,entry,map_inv₀,map_ofNat]
  ring

def middle (r s : Fin 5 → X → ℂ) := dot (r 0) (s 0) * dot (r 1) (s 1) *
  dot (r 2) (s 3) * dot (r 3) (s 4) * dot (r 4) (s 2)

def rotated (r : Fin 5 → X → ℂ) := fun i => r (first.symm i)

theorem action (r : Fin 5 → X → ℂ) : initial X *ᵥ tensor r = tensor (rotated r) :=
  RayFrame.permutation _ first

theorem middle_value (r s : Fin 5 → X → ℂ) :
    entry (follow X) (tensor r) (tensor s) = middle r s := by
  rw [entry,follow,RayFrame.permutation,tensor_dot,Fin.prod_univ_five]
  rfl

theorem first_value (u : Normal r) : phase (initial X) (tensor r) =
    dot (r 0) (r 1) * dot (r 1) (r 2) * dot (r 2) (r 0) := by
  rw [phase,action,tensor_dot,Fin.prod_univ_five]
  change _ * _ * _ * dot (r 3) (r 3) * dot (r 4) (r 4) = _
  rw [u 3,u 4,mul_one,mul_one]
  rfl

end ClockNetwork.FiveDates
