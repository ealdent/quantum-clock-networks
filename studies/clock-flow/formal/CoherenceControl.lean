import ClockFlow.CoherenceRange

/-! The command is an equal coherent superposition of two candidate
settings. Summing over its value produces the mean of the two pullbacks. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

def superpose (K F : L → Operator I) (x : Bool × L) :=
  Tag.factor Bool • (if x.1 then K x.2 else F x.2)

omit [DecidableEq I] [Fintype I] in
theorem half_scalar (X : Operator I) :
    (star (Tag.factor Bool)*Tag.factor Bool) • X=(1/2:ℝ) • X := by
  have t := Complex.normSq_eq_conj_mul_self (z:=Tag.factor Bool)
  rw [Tag.factor_square,Complex.ofReal_inv,Complex.ofReal_natCast,starRingEnd_apply] at t
  rw [← t]
  ext i j : 1
  simp [Complex.real_smul]

omit [DecidableEq I] [DecidableEq L] in
theorem weighted (K F : L → Operator I) (X : Operator I) :
    Tag.pull (superpose K F) X=(1/2:ℝ) • (Tag.pull K X + Tag.pull F X) := by
  simp only [Tag.pull,Fintype.sum_prod_type,Fintype.sum_bool,superpose,
    Bool.false_eq_true,if_true,if_false,conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,mul_comm (Tag.factor Bool) (star _),half_scalar,smul_add,smul_sum]

omit [DecidableEq L] in
theorem pull_one (K : L → Operator I) : Tag.pull K 1=gram K := by
  simp only [Tag.pull,gram,Matrix.mul_one]

omit [DecidableEq L] in
theorem normalized (k : Tag.complete K) (f : Tag.complete F) : Tag.complete (superpose K F) := by
  change gram (superpose K F)=1
  rw [← pull_one,weighted,pull_one,pull_one,show gram K=1 from k,show gram F=1 from f]
  module

omit [DecidableEq L] [Fintype L] in
theorem superpose_here (k : ∀ i, K i ∈ symmetries H) (f : ∀ i, F i ∈ symmetries H)
    (v : Bool × L) : superpose K F v ∈ symmetries H := by
  unfold superpose
  apply (symmetries H).smul_mem
  split
  · exact k _
  exact f _

end ClockFlow.Coherence
