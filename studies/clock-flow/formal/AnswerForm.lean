import ClockFlow.TagFlip

/-! A fixed classical record has positive outcome operators adding to
identity. The answers are two functions of its label. Scores use signs. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

def sign : Bool → ℝ
  | true => 1
  | false => -1

def read (G : L → Operator I) (a : L → Bool) := ∑ l, sign (a l) • G l

def parent (G : L → Operator I) := (∀ l, 0 ≤ G l) ∧ ∑ l, G l=1

def dot (A B : Operator I) := (trace (A*B)).re

def reflect (P : Operator I) := (2:ℝ) • P-1

def oddPart (U F : Operator I) := F-U*F*U

theorem sign_sq (a : Bool) : sign a * sign a=1 := by cases a <;> simp [sign]

omit [DecidableEq I] in
theorem dot_symm (X Y : Operator I) : dot X Y=dot Y X := by rw [dot,dot,trace_mul_comm]

omit [DecidableEq I] in
theorem dot_sub (X Y Z : Operator I) : dot (X-Y) Z=dot X Z-dot Y Z := by
  simp only [dot,Matrix.sub_mul,trace_sub,Complex.sub_re]

omit [DecidableEq I] in
theorem dot_read (X : Operator I) (G : L → Operator I) (a : L → Bool) :
    dot X (read G a)=∑ l, sign (a l) * dot (G l) X := by
  rw [dot_symm]
  simp only [dot,read,Matrix.sum_mul,Matrix.smul_mul,trace_sum,Complex.re_sum,
    trace_smul,Complex.smul_re,smul_eq_mul]

omit [DecidableEq I] in
theorem dot_sum (X : Operator I) (G : L → Operator I) :
    ∑ l, dot (G l) X=dot (∑ l, G l) X := by
  simp only [dot,Matrix.sum_mul,trace_sum,Complex.re_sum]

theorem dot_one (I : Type*) [Fintype I] [DecidableEq I] :
    dot (1:Operator I) 1=Fintype.card I := by
  simp only [dot,Matrix.one_mul,trace_one,Complex.natCast_re]

omit [DecidableEq I] in
theorem dot_self (h : X.IsHermitian) : dot X X=weight X := by
  rw [dot,weight,h.eq]

end ClockFlow.Answer
