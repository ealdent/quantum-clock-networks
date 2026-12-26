import ClockFlow.OrbitFill

/-! Finite matrix commutants closed under adjoints admit unitary
completion of every partial isometry, without adding a system. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}

theorem extend_part (v : isPart V) (s : selfClosed S) (a : V ∈ central S) :
    ∃ U, U ∈ unitary (Operator I) ∧ U ∈ central S ∧ U*(Vᴴ*V)=V := by
  obtain ⟨Y,b,h,k,q⟩ := defect_fill v s a
  have m : Yᴴ*V=0 := by
    simpa using congrArg Matrix.conjTranspose k
  have t : (V+Y)ᴴ*(V+Y)=1 := by
    rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,k,m,h,
      zero_add,add_zero,defect_sum]
  have n : Y*(Vᴴ*V)=0 := by
    rw [defect,conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.mul_one] at q
    exact sub_eq_self.mp q
  exact ⟨_,unitary.mem_iff.mpr ⟨t,Matrix.mul_eq_one_comm.mp t⟩,
    (central S).add_mem a b,by rw [Matrix.add_mul,n,add_zero,← Matrix.mul_assoc]; exact v⟩

theorem extend_on {J : Type*} {M N : Matrix I J ℂ}
    (s : selfClosed S) (a : V ∈ central S)
    (v : isPart V) (h : V*M=N) (k : Vᴴ*N=M) :
    ∃ U, U ∈ unitary (Operator I) ∧ U ∈ central S ∧ U*M=N := by
  obtain ⟨U,u,b,t⟩ := extend_part v s a
  have f : Vᴴ*V*M=M := by rw [Matrix.mul_assoc,h,k]
  exact ⟨_,u,b,by rw [← f,← Matrix.mul_assoc,t,h]⟩

end ClockFlow.Conserving
