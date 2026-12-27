import Formal.ClockOddMeterCommon

/-!
A unitary alignment of two entire families follows by compactness of the finite-dimensional unitary group. The labels can include every real date simultaneously.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddFlip
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed)
open UnitaryClock (Model embed drive)
open ToneRead (spin)
open scoped ComplexConjugate Matrix
open Filter Topology
variable {X I : Type} [Fintype X] [Fintype I] {J : Type}
variable {f g : J → X → ℂ} {c : J → ℂ}
variable {U V : Mat X} {C : Model U} {x y : X → ℂ} {s t b : ℝ}
variable {p q F G : X → ℝ} {d : I → ℝ}

theorem gram (h : ∀ i j, dot (f i) (f j) = dot (g i) (g j)) :
    ∃ V : Mat X, BasisChange V ∧ ∀ i, V *ᵥ f i = g i := by
  let A := fun i => {V : Mat X | V *ᵥ f i = g i}
  have r (i) : IsClosed (A i) := by
    have m : Continuous (fun V : Mat X => V *ᵥ f i) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    exact isClosed_eq m continuous_const
  have e (s : Finset J) : ({V : Mat X | BasisChange V} ∩ ⋂ i ∈ s, A i).Nonempty := by
    obtain ⟨V,w,z⟩ := RayFrame.finite h s
    exact ⟨V,w,Set.mem_iInter₂.mpr z⟩
  obtain ⟨V,w,z⟩ := (UnitaryAverage.bases X).inter_iInter_nonempty A r e
  exact ⟨V,w,Set.mem_iInter.mp z⟩

theorem align (h : Compatible f g c) :
    ∃ V : Mat X, BasisChange V ∧ ∀ i, changeBasis V (ray (f i)) = ray (g i) := by
  have e : ∀ i j, dot (f i) (f j) = dot (c i • g i) (c j • g j) := by
    intro i j
    rw [dot_scale_l,dot_scale_r,← mul_assoc,h.2]
  obtain ⟨V,w,r⟩ := gram (g:=fun i => c i • g i) e
  refine ⟨V,w,fun i => ?_⟩
  rw [RayFrame.send,r,Quadrature.scaled,h.1 i,one_smul]

end ClockNetwork.OddFlip
