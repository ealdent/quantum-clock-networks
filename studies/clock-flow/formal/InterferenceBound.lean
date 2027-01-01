import ClockFlow.InterferenceEncoding

/-! A nonzero lower bound on the overlap of two answer spaces for every common sharp source. -/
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

omit [DecidableEq L] in
theorem sum_bound (P : Operator L) (h : ∑ i, ∑ j, P i j=1) :
    1 ≤ (Fintype.card L:ℝ)^2 * weight P := by
  let f := fun x : L × L => P x.1 x.2
  have e : ∑ x, f x=1 := by rw [Fintype.sum_prod_type]; exact h
  have l := norm_sum_le univ f
  rw [e,norm_one] at l
  have t := sum_mul_sq_le_sq_mul_sq univ (fun _ : L × L => (1:ℝ)) (fun x => ‖f x‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,
    Nat.cast_mul,Fintype.sum_prod_type,Complex.sq_norm] at t
  rw [Fintype.sum_prod_type] at l
  rw [Tag.weight_sum,pow_two]
  exact (show 1≤(∑ a, ∑ b, ‖f (a,b)‖)^2 by nlinarith only [l]).trans t

omit [DecidableEq I] in
theorem invariant (p : P ∈ unitary (Operator L)) (q : Q ∈ unitary (Operator L))
    (K T : L → Operator I) (R : Operator I) :
    weight (cross (encode P K) (encode Q T) R)=weight (cross K T R) := by
  rw [rotate,← Tag.weight_adj,conjTranspose_mul,conjTranspose_conjTranspose,
    Repeat.unchanged_weight q,Tag.weight_adj,Repeat.unchanged_weight p]

theorem floor (p : P ∈ unitary (Operator L)) (q : Q ∈ unitary (Operator L))
    (c : Sharp C) (e : Sharp E) (r : GroundRelation.density S) :
    1 ≤ (Fintype.card L:ℝ)^2 * weight (cross (encode P C) (encode Q E) S) := by
  rw [invariant p q]
  exact sum_bound _ (shared c e r)

end ClockFlow.Interference
