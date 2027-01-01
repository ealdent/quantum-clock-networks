import ClockFlow.PairedOccupied

/-! The orthogonality witness remains fair for any joint input on the
occupied space of a successful fit. Testing all such inputs is equivalent
to the test on the product of the original density with itself. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def sector (R : Operator I) := fit R R ⊗ₖ fit R R

omit [DecidableEq L] in
omit [Fintype L] in
theorem pair_restrict {T : Operator (I × I)} (K : L → Operator I)
    (t : T.IsHermitian) (p : sector R*T=T) :
    pairRecord (restrict K (fit R R)) T=pairRecord K T := by
  have h : (sector R)ᴴ=sector R := by
    rw [sector,conjTranspose_kronecker,fit_adjoint rfl]
  have v : T*sector R=T := by
    simpa only [conjTranspose_mul,h,t.eq] using congrArg Matrix.conjTranspose p
  have u : two (restrict K (fit R R))=two K * sector R := by
    rw [two,two,sector,← mul_kronecker_mul,stack_product]
    rfl
  rw [pairRecord,u,Matrix.mul_assoc (two K) _ T,p,conjTranspose_mul,h,Matrix.mul_assoc,
    ← Matrix.mul_assoc T,v,pairRecord,Matrix.mul_assoc]

theorem product_sector (R : Operator I) : sector R * (R ⊗ₖ R)=R ⊗ₖ R := by
  rw [sector,← mul_kronecker_mul,fit_sends rfl]

theorem universal_null (a : Tag.complete K) (r : GroundRelation.density R)
    (h : Partition.single K R) {T : Operator (I × I)}
    (t : GroundRelation.density T) (s : sector R*T=T) :
    dot (pairRecord K T) (memory I L)=1/2 := by
  rw [memory,sign_dot (joint_density a t),← pair_restrict K t.1.isHermitian s,
    joint_read,compress_swap (occupied_separate a r h),dot,Matrix.mul_zero,
    trace_zero,Complex.zero_re,zero_div,add_zero]

theorem universal_iff [Nonempty L] (a : Tag.complete K) (r : GroundRelation.density R) :
    Partition.single K R ↔ ∀ T, GroundRelation.density T → sector R*T=T →
      dot (pairRecord K T) (memory I L)=1/2 := by
  refine ⟨fun h _ t s => universal_null a r h t s,fun b => ?_⟩
  have z := b _ (duplicate r) (product_sector R)
  rw [product_case] at z
  change dot (copies K R) _=_ at z
  rw [(scores a r).1] at z
  exact (memory_zero a r).mp (by linarith)

end ClockFlow.Paired
