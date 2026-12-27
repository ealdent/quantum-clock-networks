import ClockFlow.MirrorLocal

/-! Exact comparison with an idle arm forces equality of the two actions on the full occupied joint space. -/
noncomputable section
namespace ClockFlow.MirrorOrder
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight balance ket)
open Unseen (forget common)
open Separated (remote)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {K T : L → Operator I}
  {S : Operator (I × J)} {U V R A B : Operator I} {C E : Operator J}
  {F : G → Operator I} {Z : G → Operator J}

def copies (U : Operator I) (C : Operator J) (S : Operator (I × J)) :=
  remote I C*S=here J U*S

def visible (U : Operator I) (C : Operator J) (S : Operator (I × J)) :=
  forget (remote I C*S)=U*forget S

theorem visible_of (h : copies U C S) : visible U C S := by
  rw [visible,show remote I C*S=here J U*S from h,left]

theorem trace_left (u : U ∈ unitary (Operator I)) (S : Operator (I × J)) :
    trace (here J U*S*(here J U)ᴴ)=trace S := by
  rw [trace_mul_cycle,adj,local_mul,before u,here,one_kronecker_one,Matrix.one_mul]

theorem trace_right (c : C ∈ unitary (Operator J)) (S : Operator (I × J)) :
    trace (remote I C*S*(remote I C)ᴴ)=trace S := by
  rw [trace_mul_cycle,remote,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    before c,Matrix.one_mul,one_kronecker_one,Matrix.one_mul]

theorem trace_cross (u : U ∈ unitary (Operator I)) (h : visible U C S) :
    trace (remote I C*S*(here J U)ᴴ)=trace S := by
  rw [← Unseen.trace_forget,adj,right,show forget (remote I C*S)=U*forget S from h,trace_mul_cycle,
    before u,Matrix.one_mul,Unseen.trace_forget]

theorem force (s : 0≤S) (u : U ∈ unitary (Operator I)) (c : C ∈ unitary (Operator J))
    (h : visible U C S) : copies U C S := by
  have v := trace_cross u h
  have w := congrArg star v
  rw [← trace_conjTranspose,← trace_conjTranspose,conjTranspose_mul,
    conjTranspose_conjTranspose,conjTranspose_mul,(nonneg_iff_posSemidef.mp s).isHermitian.eq,
    ← Matrix.mul_assoc] at w
  apply Commands.agrees s
  rw [Commands.expand,trace_left u,trace_right c,v,w,sub_self]

end ClockFlow.MirrorOrder
