import ClockFlow.TwinChoice

/-! The two off-diagonal labels exhaust the probability of a single
complementary record on every normalized input. -/
noncomputable section
namespace ClockFlow.Twin
open Matrix Finset Conserving Order Repeat Recall
open Answer (dot parent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {P Q R U V A B : Operator I} {W K : Bool → Operator I}
  {T : Operator (I × (Bool × Bool))}

def offRead (X : Operator (I × (Bool × Bool))) (b : Bool × Bool) :=
  dot X (blockDiagonal (ready b 1))

theorem off_archive (K : Bool × Bool → Operator I) (R : Operator I) (b : Bool × Bool) :
    offRead (archive K R) b=mass (channel (K b) R) := by
  rw [offRead,dot,archived_test,Matrix.mul_one]
  rfl

theorem off_report (p : IsStarProjection P) (U R : Operator I) :
    offRead (report P P U R) (true,false)+offRead (report P P U R) (false,true)=
      disagree P U R := by
  rw [report,off_archive,off_archive,disagree,dot,dot,Tag.born_projection p.one_sub,
    Tag.born_projection p,← compose,← compose,← compose,← compose]
  simp only [record,bit_yes,bit_no,mass,Matrix.mul_assoc]

theorem off_static (p : IsStarProjection P) (R : Operator I) :
    offRead (staticPair P R) (true,false)+offRead (staticPair P R) (false,true)=mass R := by
  rw [staticPair,off_archive,off_archive]
  change mass (channel (1-P) R)+mass (channel P R)=mass R
  rw [mass,mass,← Tag.born_projection p.one_sub,← Tag.born_projection p]
  change dot R (1-P)+dot R P=mass R
  rw [← add_score,sub_add_cancel,dot_max]

theorem mass_preserved (u : U ∈ unitary (Operator I)) (R : Operator I) :
    mass (channel U R)=mass R := by
  rw [mass,channel,trace_mul_cycle,before u,Matrix.one_mul,mass]

end ClockFlow.Twin
