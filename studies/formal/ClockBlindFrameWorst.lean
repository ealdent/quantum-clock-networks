import Formal.ClockBlindFrameGroup

/-!
For any contrast the average is at least its value at one physical frame. The same average of the detector is used for every population and spacing.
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

def pair (R D : Mat (I → Lab)) : ℝ := (R * D).trace.re

theorem dual (M : Operator (I → Lab)) (U D : Mat (I → Lab)) :
    probability (op D) (changeBasis U (mat M)) =
      pair (mat M) (changeBasis Uᴴ D) := by
  change (mat (op D) * _).trace.re = _
  rw [BinarySign.matrix,pair,changeBasis,changeBasis,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc D,← Matrix.mul_assoc D,Matrix.trace_mul_cycle,
    Matrix.trace_mul_cycle]
  simp only [Matrix.mul_assoc]

theorem worst (m : R ∈ mixes (group I) (mat M)) (D : Mat (I → Lab)) :
    ∃ Y, Allowed (total clock) Y ∧
      pair (mat M) (changeBasis (repeatOn I Y) D) ≤ pair R D := by
  obtain ⟨_,⟨Y,g,rfl⟩,h⟩ := UnitaryAverage.actual m (compact I) (actions I) (op D)
  rw [dual,adjoint] at h
  refine ⟨Yᴴ,inverse g,?_⟩
  change pair _ _ ≤ (mat (op D) * R).trace.re at h
  rwa [BinarySign.matrix,Matrix.trace_mul_comm] at h

def value (R : Mat (I → Lab)) (f : I → Mat Lab) := pair R (RayFrame.joint f)

theorem contrast (m : R ∈ mixes (group I) (mat M)) (f g : I → Mat Lab) :
    ∃ Y, Allowed (total clock) Y ∧
      RayFrame.read M (fun i => changeBasis Y (f i)) - RayFrame.read M (fun i => changeBasis Y (g i))
      ≤ value R f - value R g := by
  obtain ⟨Y,p,q⟩ := worst m (RayFrame.joint f - RayFrame.joint g)
  have z (U : Mat (I → Lab)) :
      changeBasis U (RayFrame.joint f - RayFrame.joint g) =
        changeBasis U (RayFrame.joint f) - changeBasis U (RayFrame.joint g) := by
    rw [changeBasis,mul_sub,sub_mul];rfl
  rw [z,action,action] at q
  simp only [pair,mul_sub,Matrix.trace_sub,Complex.sub_re] at q
  exact ⟨Y,p,q⟩

end ClockNetwork.BlindFrame
