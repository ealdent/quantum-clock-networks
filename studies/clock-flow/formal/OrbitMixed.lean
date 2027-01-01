import ClockFlow.OrbitIntertwine

/-! For arbitrary mixed probes, replace unitary search by homogeneous
linear constraints and one nonvanishing determinant. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}
open scoped MatrixOrder
variable {P : Type*} {f g : P → Operator I}

theorem mixed_criterion (s : selfClosed S) :
    (∃ U, U ∈ unitary (Operator I) ∧ U ∈ central S ∧ ∀ i, channel U (f i)=g i) ↔
    ∃ X ∈ central S, IsUnit X ∧ matchesAll f g X := by
  constructor
  · rintro ⟨U,u,a,h⟩
    exact ⟨_,a,⟨⟨_,_,after u,before u⟩,rfl⟩,unitary_matches u h⟩
  rintro ⟨_,a,b,m⟩
  obtain ⟨U,u,k,q⟩ := polar_matches s a b m
  exact ⟨_,u,k,fun i => (conjugate_iff u).mpr (q i)⟩

omit [DecidableEq I] in
theorem hermitian_probes (p : ∀ i, (f i).IsHermitian) (q : ∀ i, (g i).IsHermitian) :
    matchesAll f g X ↔ ∀ i, X*f i=g i*X := by
  exact ⟨fun h i => (h i).1,fun h i =>
    ⟨h i,by rw [(p i).eq,(q i).eq,h]⟩⟩

theorem mixed_test [Nonempty I] (p : ∀ i, (f i).IsHermitian) (q : ∀ i, (g i).IsHermitian) :
    (∃ U, allowed H U ∧ selectable D (channel U) ∧ ∀ i, channel U (f i)=g i) ↔
    ∃ X ∈ options D H, X.det≠0 ∧ ∀ i, X*f i=g i*X := by
  rw [candidate_exists]
  apply (mixed_criterion (f:=f) (g:=g) (tests_adj D H)).trans
  exact exists_congr fun X => and_congr_right fun _ => by
    rw [hermitian_probes p q,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

end ClockFlow.Conserving
