import ClockFlow.OrbitSymmetry

/-! Exact reachability of a finite list of input vectors by one
symmetry-selected unitary preserving any specified charges. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}

omit [DecidableEq J] [Fintype J] in
theorem equal_of_unitary (u : U ∈ unitary (Operator I)) (a : U ∈ T)
    (h : U*M=N) : equalTests T M N := by
  intro B b
  have k := central_iff.mp b _ a
  rw [← h,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ B U,
    k.eq,← Matrix.mul_assoc,Matrix.mul_assoc Mᴴ Uᴴ,before u,Matrix.mul_one]

omit [DecidableEq J] in
theorem common_unitary (s : selfClosed S) :
    (∃ U, U ∈ unitary (Operator I) ∧ U ∈ central S ∧ U*M=N) ↔
      equalTests (central S) M N := by
  classical
  constructor
  · exact fun ⟨_,u,a,h⟩ => equal_of_unitary u a h
  intro h
  let c := Module.finBasis ℂ (central (central S : Set (Operator I)))
  have g := expanded_gram c s.central h
  have k := fit_adjoint g
  obtain ⟨U,u,a,m⟩ := extend_on s (fit_here s c h) (fit_partial g)
    (fit_sends g) (by rw [k]; exact fit_sends g.symm)
  exact ⟨_,u,a,send_original c m⟩

theorem candidate_exists [Nonempty I] {P : Operator I → Prop} :
    (∃ U, allowed H U ∧ selectable D (channel U) ∧ P U) ↔
    (∃ U, U ∈ unitary (Operator I) ∧ U ∈ options D H ∧ P U) :=
  exists_congr fun _ => by rw [← and_assoc,option_iff,and_assoc]

omit [DecidableEq J] in
theorem orbit_test [Nonempty I] :
    (∃ U, allowed H U ∧ selectable D (channel U) ∧ U*M=N) ↔
    ∀ A ∈ central (options D H : Set (Operator I)), Mᴴ*A*M=Nᴴ*A*N := by
  rw [candidate_exists]
  exact common_unitary (tests_adj D H)

omit [DecidableEq J] in
theorem conserved_orbit :
    (∃ U, allowed D U ∧ U*M=N) ↔
    ∀ A ∈ central (symmetries D : Set (Operator I)), Mᴴ*A*M=Nᴴ*A*N := by
  apply Iff.trans _ (common_unitary (M:=M) (N:=N) (with_adj D))
  exact exists_congr fun _ => by rw [allowed_iff,and_assoc]

end ClockFlow.Conserving
