import ClockFlow.InterferenceGate

/-! Exchange score for two independent coherent notebooks, without calibration of either answer basis. -/
noncomputable section
namespace ClockFlow.Interference
open Matrix Finset Conserving
open Order (archive)
open Tag (ket state weight complete)
open Partition (Sharp)
open Commands (total records)
open Repeat (bit)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
  {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {C E : L → Operator J}
  {P Q : Operator L}

open Answer (dot)

def rate (X : Operator (Bool × L)) := dot (X ⊗ₖ X) (swapTest L)

theorem observed (k : complete K) (t : complete T) (r : GroundRelation.density R) :
    rate (book K T R)=1/2+weight (cross K T R)/4 := by
  rw [rate,swap_score (book_ok k t r),Tag.weight_sum]
  congr 1
  have a : Complex.normSq (1/2)=(4:ℝ)⁻¹ := by norm_num [Complex.normSq_apply]
  simp only [join,map_mul,a,← Finset.mul_sum]
  rw [div_eq_mul_inv,mul_comm]

theorem changed (p : P ∈ unitary (Operator L)) (q : Q ∈ unitary (Operator L))
    (k : complete K) (t : complete T) (r : GroundRelation.density R) :
    rate (book (encode P K) (encode Q T) R)=rate (book K T R) := by
  rw [observed (complete_encode p k) (complete_encode q t) r,invariant p q,observed k t r]

theorem minimum [Nonempty L] (p : P ∈ unitary (Operator L)) (q : Q ∈ unitary (Operator L))
    (c : Sharp C) (e : Sharp E) (r : GroundRelation.density S) :
    1/2+1/(4*(Fintype.card L:ℝ)^2) ≤ rate (book (encode P C) (encode Q E) S) := by
  rw [changed p q c.complete e.complete r,observed c.complete e.complete r]
  have t := sum_bound _ (shared c e r)
  have z : (0:ℝ)<Fintype.card L := by positivity
  apply add_le_add_left
  field_simp
  linarith

end ClockFlow.Interference
