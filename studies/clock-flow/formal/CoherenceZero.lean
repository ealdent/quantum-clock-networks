import ClockFlow.CoherenceStationary

/-! A vanishing discrepancy transports the question on the occupied
part of the source. The proof allows arbitrary behavior on the kernel. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

omit [DecidableEq I] in
theorem through (p : P.IsHermitian) (r : R.IsHermitian) (c : Commute P R)
    (t : ∀ l, P*K l*R=K l*P*R) :
    Commute (blockDiagonal (fun _ : L => P)) (archive K R) := by
  let B := blockDiagonal (fun _ : L => P)
  have b : B.IsHermitian := charge_herm fun _ => p
  have f : B*stack K*R=stack K*P*R := by
    rw [show B=blockDiagonal (fun _ : L => P) from rfl,blocks,stack_product,
      stack_product,stack_product]
    exact congrArg stack (funext t)
  have g := congrArg Matrix.conjTranspose f
  simp only [conjTranspose_mul,b.eq,r.eq,p.eq] at g
  change B*(stack K*R*(stack K)ᴴ)=stack K*R*(stack K)ᴴ*B
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,f]
  simp only [Matrix.mul_assoc]
  rw [g,← Matrix.mul_assoc P R,c.eq,Matrix.mul_assoc]

theorem through_record (c : Commute P R) (t : U*P*R=P*U*R) (l : Bool × Bool) :
    P*Twin.record P P U l*R=Twin.record P P U l*P*R := by
  have a := Twin.quiet_bit c l.1
  have x := Twin.quiet_bit (Commute.refl P) l.1
  have y := Twin.quiet_bit (Commute.refl P) l.2
  simp only [Twin.record,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P (bit P l.2),← y.eq,Matrix.mul_assoc,
    ← Matrix.mul_assoc (bit P l.1) P,x.eq,Matrix.mul_assoc P (bit P l.1),a.eq]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (bit P l.2) P U,Matrix.mul_assoc (bit P l.2) (P*U) R,← t]
  simp only [Matrix.mul_assoc]

theorem quiet (p : IsStarProjection P) (r : GroundRelation.density R)
    (c : Commute P R) (m : disagree P U R=0) :
    Commute (system P) (archive (actual P U) R) := by
  apply through p.isSelfAdjoint r.1.isHermitian c
  rintro ⟨v,l⟩
  simp only [actual,combined,superpose,Matrix.mul_smul,Matrix.smul_mul]
  cases v
  · exact congrArg _ (through_record c (U:=1) (by rw [Matrix.one_mul,Matrix.mul_one]) l)
  exact congrArg _ (through_record c ((no_mismatch p r.1.nonneg).mp m) l)

end ClockFlow.Coherence
