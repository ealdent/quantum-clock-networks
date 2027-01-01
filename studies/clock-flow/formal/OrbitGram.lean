import ClockFlow.OrbitGeneralized

/-! Equal Gram matrices give an explicit partial isometry. Its formula
allows us to check that it commutes with additional tests. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem gram_herm (M : Matrix I J ℂ) : (Mᴴ*M).IsHermitian := by
  rw [IsHermitian,conjTranspose_mul,conjTranspose_conjTranspose]

omit [DecidableEq I] in
theorem gram_restore (M : Matrix I J ℂ) :
    M * reciprocal (Mᴴ*M) * (Mᴴ*M)=M := by
  have k := reciprocal_identity (gram_herm M)
  have g : M * (reciprocal (Mᴴ*M) * (Mᴴ*M)-1)=0 := by
    apply (conjTranspose_mul_self_mul_eq_zero M _).mp
    rw [Matrix.mul_sub,← Matrix.mul_assoc,k,Matrix.mul_one,sub_self]
  rwa [Matrix.mul_sub,← Matrix.mul_assoc,Matrix.mul_one,sub_eq_zero] at g

def fit (M N : Matrix I J ℂ) := N * reciprocal (Mᴴ*M) * Mᴴ

omit [DecidableEq I] in
theorem fit_sends (h : Mᴴ*M=Nᴴ*N) : fit M N*M=N := by
  rw [fit,h,Matrix.mul_assoc _ Mᴴ,h,gram_restore]

omit [DecidableEq I] in
theorem fit_adjoint (h : Mᴴ*M=Nᴴ*N) : (fit M N)ᴴ=fit N M := by
  rw [fit,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    reciprocal_adj (gram_herm M),← Matrix.mul_assoc,h,fit]

omit [DecidableEq I] in
theorem fit_partial (h : Mᴴ*M=Nᴴ*N) : isPart (fit M N) := by
  have b : fit M N * (fit M N)ᴴ * N=N := by
    rw [Matrix.mul_assoc,fit_adjoint h,fit_sends h.symm,fit_sends h]
  calc
    _ = fit M N * (fit M N)ᴴ * (N * reciprocal (Mᴴ*M) * Mᴴ) := rfl
    _ = fit M N := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,b,fit]

end ClockFlow.Conserving
