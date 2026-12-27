import ClockFlow.TwinRestore

/-! One commuting record of the system and a classical setting.
The setting keeps the same distribution in both models. -/
noncomputable section
namespace ClockFlow.Twin
open Matrix Finset Conserving Order Repeat Recall
open Answer (dot parent)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {P Q R U V A B : Operator I} {W K : Bool → Operator I}
  {T : Operator (I × (Bool × Bool))}

def sameBit (P : Operator I) (v : Bool × Bool) := if v.1=v.2 then bit P v.2 else 0

theorem no_insert (p : IsStarProjection P) : record P P 1=sameBit P := by
  funext ⟨a,b⟩
  simp only [record,Matrix.mul_one,sameBit]
  cases a <;> cases b <;>
    simp [bit_yes,bit_no,p.one_sub_mul_self,p.mul_one_sub_self,
      show P*P=P from p.isIdempotentElem,show (1-P)*(1-P)=1-P from p.one_sub.isIdempotentElem]

def proposed (P U : Operator I) (s : Bool) := record P P (if s then U else 1)
def decoded (P : Operator I) (s : Bool) := if s then once P else sameBit P

theorem decoded_commutes (P : Operator I) (s : Bool) (v : Bool × Bool) :
    Commute P (decoded P s v) := by
  have k : Commute P (bit P v.2) := (quiet_bit (Commute.refl P) _).symm
  cases s <;> simp only [decoded,Bool.false_eq_true,if_true,if_false,once,sameBit] <;>
    split <;> first | exact k | exact Commute.zero_right _

theorem decoded_sharp (p : IsStarProjection P) (s : Bool) (v : Bool × Bool) :
    IsStarProjection (decoded P s v) := by
  cases s <;> simp only [decoded,Bool.false_eq_true,if_true,if_false,once,sameBit] <;>
    split <;> first | exact sharp_bit p v.2 | exact ⟨zero_mul _,star_zero _⟩

theorem two_choices (r : GroundRelation.density R) (p : IsStarProjection P) (c : Commute P R)
    (z : channel U R=R) (t : disagree P U R=1) (s : Bool) :
    archive (proposed P U s) R=archive (decoded P s) R := by
  cases s
  · exact congrArg (fun F => archive F R) (no_insert p)
  exact equal_full r p c z t

theorem all_mixtures (r : GroundRelation.density R) (p : IsStarProjection P) (c : Commute P R)
    (z : channel U R=R) (t : disagree P U R=1) (w : Bool → ℝ) :
    blockDiagonal (fun s => w s • archive (proposed P U s) R)=
      blockDiagonal (fun s => w s • archive (decoded P s) R) := by
  simp only [two_choices r p c z t]

end ClockFlow.Twin
