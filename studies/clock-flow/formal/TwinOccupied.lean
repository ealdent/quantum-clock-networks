import ClockFlow.TwinOpposite

/-! Each branch agrees on the occupied input with the corresponding
single-question code applied to the rotated system. -/
noncomputable section
namespace ClockFlow.Twin
open Matrix Finset Conserving Order Repeat Recall
open Answer (dot parent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {P Q R U V A B : Operator I} {W K : Bool → Operator I}
  {T : Operator (I × (Bool × Bool))}

theorem reversed_bit (k : U*P*R=(1-P)*U*R) (a : Bool) :
    U*bit P a*R=bit P (!a)*U*R := by
  cases a
  · rw [bit_no,Bool.not_false,bit_yes,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      k,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,sub_sub_cancel]
  exact k

theorem aligned (p : IsStarProjection P) (k : U*P*R=(1-P)*U*R)
    (v : Bool × Bool) : record P P U v*R=once P v*U*R := by
  obtain ⟨a,b⟩ := v
  have q : bit P b*bit P (!a)=once P (a,b) := by
    cases a <;> cases b <;> simp [once,bit_no,bit_yes,p.one_sub_mul_self,p.mul_one_sub_self,
      show P*P=P from p.isIdempotentElem,show (1-P)*(1-P)=1-P from p.one_sub.isIdempotentElem]
  have a' := congrArg (bit P b * ·) (reversed_bit k a)
  rw [record,← q]
  simpa only [Matrix.mul_assoc] using a'

omit [DecidableEq I] in
theorem equal_block (r : R.IsHermitian) (a : A*R=P*U*R) (b : B*R=Q*U*R) :
    A*R*Bᴴ=P*channel U R*Qᴴ := by
  rw [a,Matrix.mul_assoc,right_switch r b,conjTranspose_mul]
  simp only [channel,Matrix.mul_assoc]

theorem after_image (r : 0 ≤ R) (p : IsStarProjection P) (u : U ∈ unitary (Operator I)) :
    report P P U R=staticPair P (channel U R) ↔ disagree P U R=mass R := by
  constructor
  · intro h
    rw [← off_report p,h,off_static p,mass_preserved u]
  intro h
  have k := aligned p (certainty r p u h)
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  rw [report,staticPair,archive_block,archive_block,equal_block
    (nonneg_iff_posSemidef.mp r).isHermitian (k a) (k b)]

theorem unchanged (r : GroundRelation.density R) (p : IsStarProjection P)
    (u : U ∈ unitary (Operator I)) (s : channel U R=R) :
    report P P U R=staticPair P R ↔ disagree P U R=1 := by
  have a := after_image r.1.nonneg p u
  rwa [s,mass,r.2,Complex.one_re] at a

end ClockFlow.Twin
