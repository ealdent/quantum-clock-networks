import ClockFlow.TwinError

/-! Copy the second outcome coherently, keeping all its phases, and
place the first label in its own register. -/
noncomputable section
namespace ClockFlow.Twin
open Matrix Finset Conserving Order Repeat Recall
open Answer (dot parent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {P Q R U V A B : Operator I} {W K : Bool → Operator I}
  {T : Operator (I × (Bool × Bool))}

def write (P : Operator I) (a : Bool) (b : Bool × Bool) : Operator I :=
  if b.1=a then bit P b.2 else 0

def display (P : Operator I) (W : Bool → Operator I) :=
  ∑ a, archive (write P a) (W a)

omit [Fintype I] in
theorem write_on (P : Operator I) (a b : Bool) : write P a (a,b)=bit P b := by
  simp [write]

omit [Fintype I] in
theorem write_off {a b : Bool} (n : a≠b) (P : Operator I) (c : Bool) :
    write P b (a,c)=0 := by simp [write,n]

theorem full_write (p : IsStarProjection P) (a : Bool) : Tag.complete (write P a) := by
  rw [Tag.complete,Fintype.sum_prod_type,sum_eq_single a]
  · simp only [write_on]
    exact bit_complete p
  · intro b _ n
    simp only [write_off n,Matrix.mul_zero,sum_const_zero]
  simp

theorem entry_same (P : Operator I) (W : Bool → Operator I) (i j : I) (a b d : Bool) :
    display P W (i,a,b) (j,a,d)=(bit P b*W a*(bit P d)ᴴ) i j := by
  rw [display,Matrix.sum_apply,sum_eq_single a]
  · rw [archive_block,write_on,write_on]
  · intro c _ n
    rw [archive_block,write_off (Ne.symm n),Matrix.zero_mul,Matrix.zero_mul,zero_apply]
  simp

theorem entry_off {a c : Bool} (n : a≠c) (P : Operator I) (W : Bool → Operator I)
    (i j : I) (b d : Bool) : display P W (i,a,b) (j,c,d)=0 := by
  rw [display,Matrix.sum_apply]
  apply sum_eq_zero
  intro e _
  rw [archive_block]
  by_cases h : a=e
  · subst e
    rw [write_off (Ne.symm n),conjTranspose_zero,Matrix.mul_zero,zero_apply]
  rw [write_off h,Matrix.zero_mul,Matrix.zero_mul,zero_apply]

end ClockFlow.Twin
