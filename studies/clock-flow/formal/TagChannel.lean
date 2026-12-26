import ClockFlow.TagCompare

/-! An unread operation on the first register. Count every branch,
including failures. A matched tag gives a sum of squared commutators. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}

def complete [DecidableEq I] (K : L → Operator I) := ∑ l, (K l)ᴴ*K l = 1

def report (P : Operator I) (Q : Operator J) (M : Matrix I J ℂ) (K : L → Operator I) :=
  ∑ l, gap P Q (K l*M)

theorem all_weight [DecidableEq I] (k : complete K) (M : Matrix I J ℂ) :
    ∑ l, weight (K l*M)=weight M := by
  simp only [weight,conjTranspose_mul,← Complex.re_sum,← Matrix.trace_sum]
  simp_rw [← Matrix.mul_assoc,Matrix.mul_assoc Mᴴ (K _)ᴴ]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,show ∑ l, (K l)ᴴ*K l=1 from k,Matrix.mul_one]

theorem probability [DecidableEq I] [DecidableEq J]
    (h : IsStarProjection P) (q : IsStarProjection Q) (M : Matrix I J ℂ)
    (k : complete K) : report P Q M K ∈ Set.Icc 0 (weight M) := by
  constructor
  · exact sum_nonneg fun _ _ => weight_nonneg _
  exact (sum_le_sum fun _ _ => gap_le h q _).trans_eq (all_weight k M)

theorem commutator (s : P*M=M*Q) (X : Operator I) :
    gap P Q (X*M)=weight ((P*X-X*P)*M) := by
  rw [gap,Matrix.sub_mul,Matrix.mul_assoc P,Matrix.mul_assoc X P,s,Matrix.mul_assoc]

theorem report_formula (s : P*M=M*Q) (K : L → Operator I) :
    report P Q M K=∑ l, weight ((P*K l-K l*P)*M) :=
  sum_congr rfl fun _ _ => commutator s _

theorem report_zero (s : P*M=M*Q) : report P Q M K=0 ↔
    ∀ l, (P*K l-K l*P)*M=0 := by
  rw [report_formula s,sum_eq_zero_iff_of_nonneg (fun _ _ => weight_nonneg _)]
  simp only [mem_univ,forall_const,weight_zero]

theorem report_faithful [DecidableEq I] (s : P*M=M*Q) (m : IsUnit (M*Mᴴ)) :
    report P Q M K=0 ↔ ∀ l, Commute P (K l) := by
  rw [report_zero s]
  apply forall_congr'
  intro l
  constructor
  · intro t
    apply sub_eq_zero.mp
    apply m.mul_left_inj.mp
    rw [← Matrix.mul_assoc,t,Matrix.zero_mul,Matrix.zero_mul]
  intro a
  rw [a.eq,sub_self,Matrix.zero_mul]

end ClockFlow.Tag
