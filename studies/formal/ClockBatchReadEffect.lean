import Formal.ClockOddPathClassification

/-!
An effect and its complement are positive matrices. Tensor products preserve positivity in the finite basis used here.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BatchRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (mat op)
open scoped ComplexOrder MatrixOrder Matrix Kronecker ComplexConjugate
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {T : Operator X} {M N : Operator Y} {A ρ : Mat X} {B σ : Mat Y}
variable {F : X → ℝ} {G : Y → ℝ}

theorem positive (g : Effect T) : (mat T).PosSemidef := by
  constructor
  · ext i j
    exact (Abstain.herm g j i).symm
  intro x
  change 0 ≤ dot x (op (mat T) x)
  rw [BinarySign.recover,Complex.nonneg_iff]
  refine ⟨g.lower x,Eq.symm (Complex.conj_eq_iff_im.mp ?_)⟩
  rw [dual,← g.herm]

theorem other (g : Effect T) : (1 - mat T).PosSemidef := by
  have h := positive (Abstain.complement g)
  rwa [mat,map_sub,LinearMap.toMatrix'_one] at h

theorem contract (h : A.PosSemidef) (g : (1-A).PosSemidef) : Effect (op A) := by
  refine ⟨BinarySign.symmetric h.1,fun x => h.re_dotProduct_nonneg x,fun x => ?_⟩
  have l : 0 ≤ (dot x ((1-A) *ᵥ x)).re := g.re_dotProduct_nonneg x
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dot_sub_r,dot_self,Complex.sub_re,Complex.ofReal_re] at l
  exact sub_nonneg.mp l

theorem tensor (h : A.PosSemidef) (g : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  obtain ⟨u,rfl⟩ := ProgramPacking.rays h
  obtain ⟨v,rfl⟩ := ProgramPacking.rays g
  rw [MixedReference.tensor_left]
  apply Matrix.nonneg_iff_posSemidef.mp
  refine sum_nonneg fun i _ => ?_
  rw [MixedReference.tensor_right]
  exact sum_nonneg fun j _ => by rw [MixedReference.tensor_ray];exact (ray_psd _).nonneg

end ClockNetwork.BatchRead
