import ClockFlow.InterferenceEvery

/-! A fixed readout with one command sign per source component. Equality includes all retained quantum degrees of freedom. -/
noncomputable section
namespace ClockFlow.SourceSign
open Matrix Finset Conserving
open Order (archive archive_density)
open Coherence (blend superpose actual copy system witness)
open Commands (total)
open Partition (Sharp)
open Interference (reading proposed Answers)
open Shifts
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U : Operator I} {K T : L → Operator I} {z : ℂ}

def signed (A : Operator I) (z : ℂ) :=
  superpose (fun i => z • Twin.decoded A true i) (Twin.decoded A false)

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem archive_of_columns (r : R.IsHermitian) (e : ∀ i, K i*R=T i*R) :
    archive K R=archive T R := by
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  have t := congrArg Matrix.conjTranspose (e j)
  rw [conjTranspose_mul,conjTranspose_mul,r.eq] at t
  rw [Order.archive_block,Order.archive_block,e i,Matrix.mul_assoc,t,Matrix.mul_assoc]

theorem same_columns (p : IsStarProjection A) (f : U*A*R=(1-A)*U*R) (b : U*R=z • R)
    (i : Coherence.Slots) :
    actual A U i*R=signed A z i*R := by
  rcases i with ⟨s,i⟩
  cases s
  · change (Tag.factor Bool • Twin.record A A 1 i)*R=(Tag.factor Bool • Twin.sameBit A i)*R
    rw [Twin.no_insert p]
  change (Tag.factor Bool • Twin.record A A U i)*R=(Tag.factor Bool • z • Twin.once A i)*R
  rw [Matrix.smul_mul,Twin.aligned p f,Matrix.mul_assoc,b,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul]

theorem match_component (r : GroundRelation.density R) (p : IsStarProjection A)
    (u : U ∈ unitary (Operator I)) (m : Repeat.disagree A U R=1) (b : U*R=z • R) :
    archive (actual A U) R=archive (signed A z) R :=
  archive_of_columns r.1.isHermitian
    (same_columns p (Twin.certainty r.1.nonneg p u (by rwa [Recall.mass,r.2,Complex.one_re])) b)

end ClockFlow.SourceSign
