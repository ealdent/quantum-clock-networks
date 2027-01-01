import ClockFlow.OrbitProjection

/-! A reflection can implement the same transfer in both directions
if the differences and sums are separated by a reducing projection. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}

def reflect (P : Operator I) := 1-P-P

theorem reflect_here (a : A ∈ central S) : reflect A ∈ central S :=
  (central S).sub_mem ((central S).sub_mem (central_one S) a) a

theorem reflect_unit (p : IsStarProjection A) :
    reflect A ∈ unitary (Operator I) ∧ reflect A * reflect A=1 := by
  have q : Aᴴ=A := p.isSelfAdjoint
  have h : (reflect A)ᴴ=reflect A := by simp [reflect,q]
  have k : reflect A * reflect A=1 := by
    simp only [reflect,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      show A*A=A from p.isIdempotentElem]
    abel
  exact ⟨unitary.mem_iff.mpr (by
    change (reflect A)ᴴ*reflect A=1 ∧ reflect A*(reflect A)ᴴ=1
    rw [h]; exact ⟨k,k⟩),k⟩

omit [Fintype J] [DecidableEq J] in
theorem reflect_sends (r : A*(M-N)=M-N) (s : A*(M+N)=0) : reflect A*M=N := by
  have k : A*M+A*M=M-N := by
    rw [Matrix.mul_sub] at r
    rw [Matrix.mul_add] at s
    calc
      _ = (A*M-A*N)+(A*M+A*N) := by abel
      _ = _ := by rw [r,s,add_zero]
  rw [reflect,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,sub_sub, k]
  abel

omit [Fintype J] [DecidableEq J] in
theorem exchange_tests (u : U ∈ unitary (Operator I)) (a : U ∈ T)
    (h : U*M=N) (k : U*N=M) :
    ∀ B ∈ central T, Mᴴ*B*N=Nᴴ*B*M := by
  intro B b
  have t := central_iff.mp b _ a
  calc
    _ = (U*M)ᴴ*B*(U*N) := by
      rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ B U,
        t.eq,← Matrix.mul_assoc,Matrix.mul_assoc Mᴴ Uᴴ,before u,Matrix.mul_one]
    _ = _ := by rw [h,k]

end ClockFlow.Conserving
