import ClockFlow.OrbitInvariant

/-! Project onto the span tested by an entire commutant. The
projection is itself in the algebra of possible matrices. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}
variable {Z : Type*} [Fintype Z] (b : Module.Basis Z ℂ (central T))

omit [DecidableEq I] in
theorem fit_projection (M : Matrix I J ℂ) : IsStarProjection (fit M M) := by
  have e : (fit M M)ᴴ=fit M M := fit_adjoint rfl
  have k : fit M M * fit M M=fit M M := by
    calc
      _ = fit M M * (M * reciprocal (Mᴴ*M) * Mᴴ) := rfl
      _ = fit M M := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,fit_sends rfl,fit]
  exact ⟨k,e⟩

omit [Fintype J] [DecidableEq J] [Fintype Z] in
theorem expanded_orthogonal (s : selfClosed T) (h : ∀ A ∈ central T, Mᴴ*A*N=0) :
    (expanded b M)ᴴ*N=0 := by
  ext ⟨i,k⟩ l : 1
  have g := h _ (central_adj s (b i).property)
  have x : ((b i).val*M)ᴴ*N=0 := by rw [conjTranspose_mul,g]
  exact congrArg (fun X => X k l) x

omit [DecidableEq J] in
theorem split_spans (s : selfClosed S)
    (h : ∀ A ∈ central (central S : Set (Operator I)), Mᴴ*A*N=0) :
    ∃ P ∈ central S, IsStarProjection P ∧ P*M=M ∧ P*N=0 := by
  classical
  let c := Module.finBasis ℂ (central (central S : Set (Operator I)))
  have g : equalTests (central S) M M := fun _ _ => rfl
  refine ⟨_,fit_here s c g,fit_projection _,send_original c (fit_sends rfl),?_⟩
  rw [fit,Matrix.mul_assoc,expanded_orthogonal c s.central h,Matrix.mul_zero]

end ClockFlow.Conserving
