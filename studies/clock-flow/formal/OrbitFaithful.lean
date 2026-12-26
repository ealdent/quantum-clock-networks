import ClockFlow.OrbitCount

/-! When the reduced density itself belongs to the matrix algebra,
its support must fill the system to determine a whole device. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}

omit [DecidableEq J] in
theorem left_restore (M : Matrix I J ℂ) :
    reciprocal (M*Mᴴ)*(M*Mᴴ)*M=M := by
  have g := reciprocal_identity (isHermitian_mul_conjTranspose_self M)
  have t : (reciprocal (M*Mᴴ)*(M*Mᴴ)-1)*M=0 := by
    apply (mul_self_mul_conjTranspose_eq_zero M _).mp
    rw [Matrix.sub_mul,Matrix.one_mul]
    have w : Commute (reciprocal (M*Mᴴ)) (M*Mᴴ) := by
      apply one_test.mp
      exact reciprocal_here (isHermitian_mul_conjTranspose_self M)
        (one_test.mpr (Commute.refl _))
    rw [w.eq,g,sub_self]
  rwa [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at t

omit [DecidableEq J] in
theorem faithful_enough (h : IsUnit (M*Mᴴ)) : determines S M := by
  intro Z _ z
  apply h.mul_left_inj.mp
  rw [← Matrix.mul_assoc,z,Matrix.zero_mul,Matrix.zero_mul]

omit [DecidableEq J] in
theorem needs_support (h : M*Mᴴ ∈ central S) : determines S M ↔ IsUnit (M*Mᴴ) := by
  refine ⟨fun k => ?_,faithful_enough⟩
  have a := reciprocal_here (isHermitian_mul_conjTranspose_self M) h
  have t : reciprocal (M*Mᴴ)*(M*Mᴴ)=1 := k.eq (central_mul a h)
    (central_one S) (by rw [left_restore,Matrix.one_mul])
  exact ⟨⟨_,_,Matrix.mul_eq_one_comm.mp t,t⟩,rfl⟩

omit [DecidableEq J] in
theorem supplied_support {k : K} (h : D k=M*Mᴴ) (a : M*Mᴴ ∈ symmetries H) :
    determines (tests D H) M ↔ IsUnit (M*Mᴴ) := by
  have t : D k ∈ options D H := supplied k (h.symm ▸ a)
  exact needs_support (h ▸ t)

end ClockFlow.Conserving
