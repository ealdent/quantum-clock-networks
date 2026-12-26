import ClockFlow.OrbitGram

/-! It suffices to commute on the initial span in the forward
direction and on the final span in the adjoint direction. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}

omit [DecidableEq I] in
theorem part_commutes (v : isPart V)
    (h : (V*A-A*V)*Vᴴ=0) (k : Vᴴ*(V*A-A*V)=0) : Commute V A := by
  have a : V*A*Vᴴ=A*V*Vᴴ := sub_eq_zero.mp (by rwa [Matrix.sub_mul] at h)
  have b : V*(Vᴴ*(V*A))=V*(Vᴴ*(A*V)) := by
    rw [Matrix.mul_sub,sub_eq_zero] at k
    rw [k]
  have r : V*Vᴴ*V=V := v
  have q : A*V=V*A*Vᴴ*V := by
    rw [a,Matrix.mul_assoc A,Matrix.mul_assoc A,r]
  calc
    V*A = V*(Vᴴ*(V*A)) := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r]
    _ = V*(Vᴴ*(A*V)) := b
    _ = V*(Vᴴ*(V*A*Vᴴ*V)) := by rw [← q]
    _ = A*V := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,r,← q]

omit [DecidableEq I] in
theorem fit_commutes (h : Mᴴ*M=Nᴴ*N)
    (k : (fit M N*A-A*fit M N)*M=0)
    (b : (fit N M*Aᴴ-Aᴴ*fit N M)*N=0) : Commute (fit M N) A := by
  apply part_commutes (fit_partial h)
  · rw [fit_adjoint h]
    change _ * (M * reciprocal (Nᴴ*N) * Nᴴ) = 0
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,k,Matrix.zero_mul,Matrix.zero_mul]
  have y := congrArg Matrix.conjTranspose b
  rw [conjTranspose_mul,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,fit_adjoint h.symm,conjTranspose_zero,Matrix.mul_sub,
    sub_eq_zero] at y
  rw [fit_adjoint h]
  change M * reciprocal (Nᴴ*N) * Nᴴ * _ = 0
  rw [Matrix.mul_assoc,Matrix.mul_sub,y,sub_self,Matrix.mul_zero]

end ClockFlow.Conserving
