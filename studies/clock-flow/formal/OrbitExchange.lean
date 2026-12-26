import ClockFlow.OrbitReflection

/-! An exact criterion for one legal involution exchanging two whole
lists. A unitary exchanging them can always be replaced by an involution. -/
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
theorem reflection_test (s : selfClosed S) :
    (∃ U, U ∈ unitary (Operator I) ∧ U ∈ central S ∧ U*M=N ∧ U*U=1) ↔
      equalTests (central S) M N ∧
      ∀ A ∈ central (central S : Set (Operator I)), Mᴴ*A*N=Nᴴ*A*M := by
  constructor
  · rintro ⟨U,u,a,h,k⟩
    have t : U*N=M := by rw [← h,← Matrix.mul_assoc,k,Matrix.one_mul]
    exact ⟨equal_of_unitary u a h,exchange_tests u a h t⟩
  rintro ⟨h,b⟩
  have g : ∀ A ∈ central (central S : Set (Operator I)), (M-N)ᴴ*A*(M+N)=0 := by
    intro A a
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_add,
      h A a,b A a,add_comm,sub_self]
  obtain ⟨P,a,p,r,t⟩ := split_spans s g
  exact ⟨_,(reflect_unit p).1,reflect_here a,reflect_sends r t,(reflect_unit p).2⟩

omit [DecidableEq J] in
theorem exchange_iff [Nonempty I] :
    (∃ U, allowed H U ∧ selectable D (channel U) ∧ U*M=N ∧ U*U=1) ↔
      ∀ A ∈ central (options D H : Set (Operator I)),
        Mᴴ*A*M=Nᴴ*A*N ∧ Mᴴ*A*N=Nᴴ*A*M := by
  rw [candidate_exists]
  rw [show (∀ A ∈ central (options D H : Set (Operator I)), Mᴴ*A*M=Nᴴ*A*N ∧
      Mᴴ*A*N=Nᴴ*A*M) ↔ (equalTests (options D H) M N ∧
      ∀ A ∈ central (options D H : Set (Operator I)), Mᴴ*A*N=Nᴴ*A*M) from by
        simp only [equalTests,forall_and]]
  exact reflection_test (tests_adj D H)

omit [DecidableEq J] in
theorem exchange_upgrade [Nonempty I]
    (a : allowed H U) (b : selectable D (channel U)) (h : U*M=N) (k : U*N=M) :
    ∃ V, allowed H V ∧ selectable D (channel V) ∧ V*M=N ∧ V*V=1 := by
  have m := (option_iff.mp ⟨a,b⟩).2
  exact exchange_iff.mpr fun _ q =>
    ⟨equal_of_unitary a.1 m h _ q,exchange_tests a.1 m h k _ q⟩

end ClockFlow.Conserving
