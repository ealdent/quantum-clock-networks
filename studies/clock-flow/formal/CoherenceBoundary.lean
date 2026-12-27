import ClockFlow.CoherenceExtract

/-! Exact criterion for the controlled output to be stationary with
respect to the binary question as well as the background charges. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

theorem diagonal_iff (p : IsStarProjection P) (u : U ∈ unitary (Operator I))
    (r : GroundRelation.density R) :
    Commute (system P) (archive (actual P U) R) ↔
    Commute P R ∧ disagree P U R=0 := by
  constructor
  · intro c
    refine ⟨recover p c,?_⟩
    have z := null_value p (archive_density (actual_ok p u) r) c U
    linarith [margin p u r,disagreement_nonneg p U r.1.nonneg]
  exact fun ⟨c,m⟩ => quiet p r c m

theorem copy_quiet (p : IsStarProjection P) (c : Commute P R) :
    Commute (system P) (archive (copy P) R) := by
  apply archive_commutes p.isSelfAdjoint _ c
  rintro ⟨s,l⟩
  cases s
  · exact (Twin.decoded_commutes P false l).smul_right _
  exact (Twin.decoded_commutes P true l).smul_right _

theorem copy_fair (p : IsStarProjection P) (r : GroundRelation.density R) (c : Commute P R)
    (U : Operator I) : dot (archive (copy P) R) (witness P U)=1/2 :=
  null_value p (archive_density (copy_ok p) r) (copy_quiet p c) U

theorem contrast (p : IsStarProjection P) (u : U ∈ unitary (Operator I))
    (r : GroundRelation.density R) (c : Commute P R) (m : disagree P U R=1)
    (z : channel U R=R) :
    (∀ s, archive (Twin.proposed P U s) R=archive (Twin.decoded P s) R) ∧
    dot (archive (actual P U) R) (witness P U)=1 ∧
    dot (archive (copy P) R) (witness P U)=1/2 :=
  ⟨Twin.two_choices r p c z m,certain p u r m,copy_fair p r c _⟩

end ClockFlow.Coherence
