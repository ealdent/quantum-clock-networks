import Formal.ClockBlindFrameJoint

/-!
All simultaneous energy-preserving changes of the physical clock frame form a compact family of unitary actions on the input ports.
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
local instance (priority := 2000) : DecidableEq (I → X) := fun x y => Classical.propDecidable (x=y)
variable {Y : Mat Lab} {R D : Mat (I → Lab)}

def group (I : Type) [Fintype I] := repeatOn I '' {W | Allowed (total clock) W}

theorem inverse (g : Allowed L U) : Allowed L Uᴴ := by
  have f : Uᴴ * U = 1 := g.1
  have b := Matrix.mul_eq_one_comm.mp f
  refine ⟨by rw [BasisChange,Matrix.conjTranspose_conjTranspose,b],?_⟩
  have u := congrArg (fun Z => Uᴴ * Z * Uᴴ) g.2.eq
  dsimp only at u
  rw [mul_assoc Uᴴ _ Uᴴ,mul_assoc _ U Uᴴ,b,mul_one,← mul_assoc Uᴴ U,f,one_mul] at u
  exact u.symm

local instance (priority := 2100) : DecidableEq Lab := fun x y => Classical.propDecidable (x=y)

theorem actions (I : Type) [Fintype I] : Actions (group I) where
  id := ⟨1,⟨UnitaryAverage.identity _,Commute.one_right _⟩,identity I Lab⟩
  mul := by
    rintro _ ⟨U,g,rfl⟩ _ ⟨V,h,rfl⟩
    exact ⟨U*V,OddFlip.together g h,(mul I U V).symm⟩
  preserves := by
    rintro _ ⟨U,h,rfl⟩
    exact BlindFrame.preserves I h.1

theorem compact (I : Type) [Fintype I] : IsCompact (group I) := by
  have k : Continuous (repeatOn I (X:=Lab)) :=
    continuous_matrix (fun x y => continuous_finset_prod _ fun i _ =>
      continuous_id.matrix_elem (x i) (y i))
  exact (OddFlip.compact clock).image k

end ClockNetwork.BlindFrame
