import Formal.ClockMixedReferenceOccupied

/-!
Born probabilities on independent density matrices. Equality on all
unnormalized vectors suffices for all positive system matrices.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.MixedReference
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {H P : Operator X} {K : Operator Y} {E : I → ℝ}

omit [Fintype X] [Fintype Y] in
theorem tensor_ray (u : X → ℂ) (v : Y → ℂ) :
    ray u ⊗ₖ ray v = ray (product u v) := by
  ext ⟨x,y⟩ ⟨a,b⟩
  simp [ray,Matrix.vecMulVec_apply,product]
  ring

omit [Fintype X] [Fintype Y] in
theorem tensor_left (u : J → Mat X) (v : Mat Y) :
    (∑ i, u i) ⊗ₖ v = ∑ i, u i ⊗ₖ v := by
  ext ⟨x,y⟩ ⟨a,b⟩
  simp [Matrix.sum_apply,sum_mul]

omit [Fintype X] [Fintype Y] in
theorem tensor_right (u : Mat X) (v : J → Mat Y) :
    u ⊗ₖ (∑ i, v i) = ∑ i, u ⊗ₖ v i := by
  ext ⟨x,y⟩ ⟨a,b⟩
  simp [Matrix.sum_apply,mul_sum]

theorem sum_prob (T : Operator X) (u : J → Mat X) :
    probability T (∑ i, u i) = ∑ i, probability T (u i) := by
  simp only [probability,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]

theorem extend (T : Operator (X × Y)) (σ : Mat Y) (A : Challenge.Reader H I)
    (g : ∀ x, probability T (ray x ⊗ₖ σ) = A.yes x)
    {ρ : Mat X} (p : ρ.PosSemidef) :
    probability T (ρ ⊗ₖ σ) = probability (induced A) ρ := by
  obtain ⟨v,rfl⟩ := ProgramPacking.rays p
  simp only [tensor_left,sum_prob,g,prob_ray,BinaryStates.recover]

theorem pure (A : Challenge.Reader H Y) {ρ : Mat X} (p : ρ.PosSemidef) :
    probability A.T (ρ ⊗ₖ ray A.r.state) = probability (induced A) ρ := by
  apply extend _ _ A _ p
  intro x
  rw [tensor_ray,prob_ray]
  rfl

end ClockNetwork.MixedReference
