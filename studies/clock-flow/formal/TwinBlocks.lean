import ClockFlow.TwinDisplay

/-! For an initially undisturbed sharp question the coherent archive
equals the displayed ensemble. Off-diagonal blocks in the second label
are not discarded. -/
noncomputable section
namespace ClockFlow.Twin
open Matrix Finset Conserving Order Repeat Recall
open Answer (dot parent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {P Q R U V A B : Operator I} {W K : Bool → Operator I}
  {T : Operator (I × (Bool × Bool))}

def record (P Q U : Operator I) (v : Bool × Bool) :=
  bit P v.2 * U * bit Q v.1

def report (P Q U R : Operator I) := archive (record P Q U) R

theorem report_display (q : IsStarProjection Q) (k : Commute Q R) (P U : Operator I) :
    report P Q U R=display P (selected Q U R) := by
  ext ⟨i,a,b⟩ ⟨j,c,d⟩ : 1
  rw [report,archive_block]
  by_cases h : a=c
  · subst c
    rw [entry_same]
    simp only [record,selected,channel,conjTranspose_mul,Matrix.mul_assoc]
  rw [entry_off h,record,record,conjTranspose_mul,show (bit Q c)ᴴ=bit Q c from
    (sharp_bit q c).isSelfAdjoint]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (bit Q a) R,(quiet_bit k a).eq,Matrix.mul_assoc R,
    ← Matrix.mul_assoc (bit Q a) (bit Q c),mutually_exclusive q h]
  simp

def once (P : Operator I) (v : Bool × Bool) := if v.1=v.2 then 0 else bit P v.2

theorem two_as_one (p : IsStarProjection P) : record P (1-P) 1=once P := by
  funext ⟨a,b⟩
  simp only [record,Matrix.mul_one,once]
  cases a <;> cases b <;>
    simp [bit_yes,bit_no,p.one_sub_mul_self,p.mul_one_sub_self,sub_sub_cancel,
      show P*P=P from p.isIdempotentElem,show (1-P)*(1-P)=1-P from p.one_sub.isIdempotentElem]

end ClockFlow.Twin
