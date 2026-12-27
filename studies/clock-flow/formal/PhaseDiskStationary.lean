import ClockFlow.PhaseDiskOptimum

/-! All clock settings and their rejection tests respect the same constraint. The attaining source extension remains at zero charge. -/
noncomputable section
namespace ClockFlow.PhaseDisk
open Matrix Finset Conserving
open Order (archive)
open Tag (complete weight)
open Answer (dot dot_symm dot_scale dot_sum Symmetry)
open Recall (mass dot_max add_score scale_score)
open PhaseLaw (mixture reject)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D G : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype D] [Fintype G] {R A B X Y U V : Operator I}
  {K T : L → Operator I} {z : ℂ} {W : D → Operator I} {a : D → ℂ}
  {F : G → Operator I} {Z : G → D → ℂ}

open Shifts Interference
open PhaseLaw (commands swapLevels Pair through steady)
open Coherence (archive_kernel)

def experiment (s : Bool) := through (reading true) (reading false) (commands s)
def test (s : Bool) := reject (reading true) (reading false) (commands s)

theorem state_test (s : Bool) :
    GroundRelation.density (archive (experiment s) Shifts.mixture) ∧
    Coherence.system (H ())*archive (experiment s) Shifts.mixture=0 ∧
    IsStarProjection (test s) ∧ Commute (Coherence.system (H ())) (test s) ∧
    dot (archive (experiment s) Shifts.mixture) (test s)=0 := by
  have b := (reading_ok true).complete
  have c := (reading_ok false).complete
  have u := PhaseLaw.allowed s
  have a : Commute (H ()) (commands s) := (u.2 ()).symm
  have v (t : Bool) (i : Answers) : Commute (H ()) (reading t i) :=
    (central_iff.mp (Twin.fits_both t i).1 _ ⟨(),Or.inl rfl⟩).symm
  refine ⟨Order.archive_density (PhaseLaw.complete_through b c u.1) mix_density,?_,
    PhaseLaw.sharp b c u.1,PhaseLaw.legal _ _ _ Coherence.balanced_charge (v true) (v false) a,
    PhaseLaw.zero b c u.1 mix_density.1.nonneg⟩
  apply archive_kernel _ mix_constraint
  intro i
  unfold experiment through Coherence.superpose
  split
  · exact ((v true _).mul_right a).smul_right _
  exact (v false _).smul_right _

omit [DecidableEq I] in
theorem hidden_kernel (s : ∀ i, Commute (F i) R)
    (x : G → ℝ) (b : Bool) (z : A*R=0) :
    A*pieces F x R b=0 := by
  have g := (form_stays s x).eq
  unfold pieces like
  cases b <;> simp [g,← Matrix.mul_assoc,z,Matrix.mul_add]

end ClockFlow.PhaseDisk
