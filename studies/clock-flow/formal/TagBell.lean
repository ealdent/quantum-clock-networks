import ClockFlow.TagCharge

/-! One maximally entangled reference works for all questions at once.
Its reduced density is uniform even when the joint state is charge-sharp. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}
variable [DecidableEq I]

def factor (I : Type*) [Fintype I] : ℂ := (Real.sqrt (Fintype.card I))⁻¹

def bell (I : Type*) [Fintype I] [DecidableEq I] : Operator I :=
  factor I • (1:Operator I)

theorem factor_square (I : Type*) [Fintype I] :
    Complex.normSq (factor I)=(Fintype.card I:ℝ)⁻¹ := by
  rw [factor,map_inv₀,Complex.normSq_ofReal,← sq,Real.sq_sqrt (by positivity)]

theorem bell_matches (P : Operator I) : P*bell I=bell I*P := by
  rw [bell,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]

theorem bell_marginal (I : Type*) [Fintype I] [DecidableEq I] :
    bell I * (bell I)ᴴ = (Fintype.card I:ℂ)⁻¹ • (1:Operator I) := by
  have q := Complex.normSq_eq_conj_mul_self (z:=factor I)
  rw [factor_square,Complex.ofReal_inv,Complex.ofReal_natCast,starRingEnd_apply] at q
  rw [bell,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    mul_comm (factor I),← q,Matrix.one_mul]

theorem bell_unit (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] : weight (bell I)=1 := by
  apply Complex.ofReal_injective
  rw [weight_cast,trace_mul_comm,bell_marginal,trace_smul,smul_eq_mul,trace_one,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),Complex.ofReal_one]

theorem bell_report (P : Operator I) (K : L → Operator I) :
    report P P (bell I) K =
      (Fintype.card I:ℝ)⁻¹ * ∑ l, weight (P*K l-K l*P) := by
  rw [report_formula (bell_matches _),mul_sum]
  exact sum_congr rfl fun l _ => by
    rw [bell,Matrix.mul_smul,Matrix.mul_one,weight_scale,factor_square]

theorem bell_zero [Nonempty I] : report P P (bell I) K=0 ↔ ∀ l, Commute P (K l) := by
  rw [bell_report,mul_eq_zero,or_iff_right (by positivity),
    sum_eq_zero_iff_of_nonneg (fun _ _ => weight_nonneg _)]
  simp only [mem_univ,forall_const,weight_zero,sub_eq_zero,Commute,SemiconjBy]

end ClockFlow.Tag
