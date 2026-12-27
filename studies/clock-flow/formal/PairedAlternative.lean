import ClockFlow.PairedSector
import ClockFlow.CoherenceBlend

/-! Two questions on one supported answer sector can be replaced by
one question with a fixed first label. This alternative can depend on
the sector. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

open Repeat

def sequence (P Q : Operator I) := Twin.record P Q 1

theorem sequence_ok (p : IsStarProjection P) (q : IsStarProjection Q) :
    Tag.complete (sequence P Q) := by
  rw [Tag.complete,Fintype.sum_prod_type]
  simp only [sequence,Twin.record,Matrix.mul_one,close_bit p]
  exact bit_complete q

theorem sequence_total (P Q : Operator I) : ∑ i, sequence P Q i=1 := by
  rw [Fintype.sum_prod_type]
  simp only [sequence,Twin.record,Matrix.mul_one,← Matrix.sum_mul,Fintype.sum_bool,
    bit_yes,bit_no,add_sub_cancel,Matrix.one_mul]

theorem decoder (p : IsStarProjection P) (a : Bool) : Partition.Sharp (Twin.write P a) := by
  constructor
  · intro i
    rw [Twin.write]
    split
    · exact Twin.sharp_bit p _
    exact ⟨zero_mul _,star_zero _⟩
  · rintro ⟨b,c⟩ ⟨d,e⟩ z
    by_cases m : b=a
    · subst b
      by_cases n : d=a
      · subst d
        rw [Twin.write_on,Twin.write_on]
        exact Twin.mutually_exclusive p (fun h => z (by rw [h]))
      rw [Twin.write_off n,Matrix.mul_zero]
    rw [Twin.write_off m,Matrix.zero_mul]
  rw [Partition.resolves,Fintype.sum_prod_type,sum_eq_single a]
  · simp only [Twin.write_on,Fintype.sum_bool,bit_yes,bit_no,add_sub_cancel]
  · intro b _ n
    simp only [Twin.write_off n,sum_const_zero]
  simp

theorem known (p : IsStarProjection P) (q : IsStarProjection Q) (a : Bool) :
    Partition.single (sequence P Q) (bit Q a) := by
  refine ⟨_,_,decoder p a,Partition.same_occupied (Twin.sharp_bit q a).isSelfAdjoint ?_⟩
  rintro ⟨b,d⟩
  rw [sequence,Twin.record,Matrix.mul_one,Matrix.mul_assoc]
  by_cases n : b=a
  · subst b
    rw [Twin.write_on,show bit Q a*bit Q a=bit Q a from (Twin.sharp_bit q a).isIdempotentElem]
  rw [Twin.write_off n,Twin.mutually_exclusive q n,Matrix.mul_zero,Matrix.zero_mul]

end ClockFlow.Paired
