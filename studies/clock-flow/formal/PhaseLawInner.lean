import ClockFlow.PhaseLawIso

/-! Compression against the opposite control cancels the unchanged part on all inputs. -/
noncomputable section
namespace ClockFlow.PhaseLaw
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight)
open Coherence (superpose rangeTest)
open Answer (dot)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U V X : Operator I} {K T : L → Operator I} {z : ℂ}

omit [DecidableEq L] in
theorem inner (k : complete K) (t : complete T) (U V : Operator I) :
    (stack (through K T U))ᴴ * stack (through K T V)=(1/2:ℂ) • (Uᴴ*V+1) := by
  have g : (∑ i, (K i*U)ᴴ*(K i*V))=Uᴴ*V := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc (K _)ᴴ (K _)]
    rw [← Matrix.mul_sum,← Matrix.sum_mul,show ∑ i, (K i)ᴴ*K i=1 from k,Matrix.one_mul]
  rw [SourceSign.inner]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,through,superpose,
    Bool.false_eq_true,if_true,if_false,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_comm (Tag.factor Bool) (star _),Commands.half,← smul_sum,g,
    show ∑ i, (T i)ᴴ*T i=1 from t]

omit [DecidableEq L] in
theorem opposite (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I)) (V : Operator I) :
    U*((stack (through K T (-U)))ᴴ * stack (through K T V))=(1/2:ℂ) • (U-V) := by
  rw [inner k t,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,conjTranspose_neg,Matrix.neg_mul,
    Matrix.mul_neg,← Matrix.mul_assoc,after u,Matrix.one_mul,neg_add_eq_sub]

omit [DecidableEq L] in
theorem columns (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I))
    (V M : Operator I) :
    weight ((stack (through K T (-U)))ᴴ * stack (through K T V) * M)=weight ((U-V)*M)/4 := by
  rw [← Repeat.unchanged_weight u,← Matrix.mul_assoc,opposite k t u,
    Matrix.smul_mul,Tag.weight_scale]
  have b : Complex.normSq (1/2)=1/4 := by norm_num [Complex.normSq_apply]
  rw [b]
  ring

end ClockFlow.PhaseLaw
