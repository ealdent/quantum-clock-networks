import ClockFlow.TagBell

/-! A static common source with a fixed remote readout. Each
local choice is complete and commutes with that readout. The source
may include arbitrary entangled and hidden registers. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}

theorem parallel_probability [DecidableEq I] (k : complete K)
    (a : ∀ l, Commute P (K l)) (M : Matrix I J ℂ) (Q : Operator J) :
    report P Q M K = gap P Q M := by
  rw [report,gap]
  apply Eq.trans _ (all_weight k (P*M-M*Q))
  apply sum_congr rfl
  intro l _
  rw [gap,Matrix.mul_sub,← Matrix.mul_assoc P,(a l).eq,
    Matrix.mul_assoc,Matrix.mul_assoc]

theorem parallel_effect (a : Commute P X) : Xᴴ*P*X=(Xᴴ*X)*P := by
  rw [Matrix.mul_assoc,a.eq,← Matrix.mul_assoc]

def remote (R T : Operator I) (K : L → Operator I) :=
  (trace (R * (∑ l, (K l)ᴴ*T*K l))).re

theorem no_signal [DecidableEq I] (k : complete K) (a : ∀ l, Commute F (K l))
    (R : Operator I) : remote R F K=(trace (R*F)).re := by
  have m : (∑ l, (K l)ᴴ*F*K l) = F := by
    simp_rw [fun l => parallel_effect (a l)]
    rw [← Matrix.sum_mul,show ∑ l, (K l)ᴴ*K l=1 from k,Matrix.one_mul]
  rw [remote,m]

theorem no_signal_pair [DecidableEq I] {D : Type*} [Fintype D]
    {W : D → Operator I} (k : complete K) (w : complete W)
    (a : ∀ l, Commute F (K l)) (b : ∀ l, Commute F (W l))
    (R : Operator I) : remote R F K=remote R F W := by
  rw [no_signal k a,no_signal w b]

theorem joint_effect (a : Commute P X)
    (M : Matrix I J ℂ) : weight (P*(X*M))=weight (X*(P*M)) := by
  rw [← Matrix.mul_assoc,a.eq,Matrix.mul_assoc]

end ClockFlow.Tag
