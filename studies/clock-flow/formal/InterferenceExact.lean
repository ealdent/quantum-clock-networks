import ClockFlow.InterferenceAttain

/-! Uniform independent answers attain the universal lower bound. -/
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

theorem rectangle (i j : L) :
    cross (ask Prod.fst) (ask Prod.snd) (fair (L × L)) i j=
      (Fintype.card (L × L):ℂ)⁻¹ := by
  rw [cross,of_apply,fair,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,trace_smul,
    show (ask (@Prod.snd L L) j)ᴴ=ask Prod.snd j from (ask_one _ _).isSelfAdjoint]
  simp [ask,trace,Fintype.sum_prod_type]

theorem exact_bound [Nonempty L] :
    rate (book (ask Prod.fst) (ask Prod.snd) (fair (L × L)))=
      1/2+1/(4*(Fintype.card L:ℝ)^2) := by
  rw [observed (ask_sharp _).complete (ask_sharp _).complete (fair_ok _),Tag.weight_sum]
  simp only [rectangle,map_inv₀,map_mul,Complex.normSq_natCast,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_prod,Nat.cast_mul]
  have z : (Fintype.card L:ℝ)≠0 := by positivity
  field_simp

end ClockFlow.Interference
