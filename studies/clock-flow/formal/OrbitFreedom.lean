import ClockFlow.OrbitSupport

/-! A free phase on the untested complement gives distinguishable
unitaries with exactly the prescribed action on the inputs. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}

def freedom (P : Operator I) (z : ℂ) := P+z • (1-P)

theorem freedom_valid (a : A ∈ central S) (p : IsStarProjection A)
    {z : ℂ} (k : star z*z=1) :
    freedom A z ∈ unitary (Operator I) ∧ freedom A z ∈ central S := by
  have h : Aᴴ=A := p.isSelfAdjoint
  have q : A*A=A := p.isIdempotentElem
  have l : A*(1-A)=0 := by rw [Matrix.mul_sub,Matrix.mul_one,q,sub_self]
  have r : (1-A)*A=0 := by rw [Matrix.sub_mul,Matrix.one_mul,q,sub_self]
  have d : (1-A)*(1-A)=1-A := by rw [Matrix.sub_mul,Matrix.one_mul,l,sub_zero]
  have t : (freedom A z)ᴴ*freedom A z=1 := by
    rw [freedom,conjTranspose_add,conjTranspose_smul,conjTranspose_sub,conjTranspose_one,
      h,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,q,Matrix.smul_mul,r,smul_zero,
      Matrix.mul_smul,l,smul_zero,Matrix.smul_mul,Matrix.mul_smul,smul_smul,k,one_smul,d,
      add_zero,zero_add,add_sub_cancel]
  exact ⟨unitary.mem_iff.mpr ⟨t,Matrix.mul_eq_one_comm.mp t⟩,
    (central S).add_mem a ((central S).smul_mem _ ((central S).sub_mem (central_one S) a))⟩

omit [DecidableEq J] [Fintype J] in
theorem freedom_keeps (h : A*M=M) (z : ℂ) : freedom A z*M=M := by
  rw [freedom,Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,h,
    sub_self,smul_zero,add_zero]

theorem freedom_injective (h : A≠1) : Function.Injective (freedom A) := by
  intro z w k
  have n : 1-A≠0 := sub_ne_zero.mpr (Ne.symm h)
  have b : (z-w) • (1-A)=0 := by
    rw [sub_smul,sub_eq_zero]
    exact add_left_cancel k
  exact sub_eq_zero.mp ((smul_eq_zero.mp b).resolve_right n)

end ClockFlow.Conserving
