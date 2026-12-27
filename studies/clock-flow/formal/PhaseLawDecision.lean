import ClockFlow.PhaseLawScore

/-! Every subnormalized hidden branch must have the required phase on its entire occupied subspace. -/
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

variable [Fintype D] {W : D → Operator I} {a : D → ℂ}

def mixture (K T : L → Operator I) (a : D → ℂ) (W : D → Operator I) :=
  ∑ d, archive (scalar K T (a d)) (W d)

omit [DecidableEq L] in
theorem model_score (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I))
    (w : ∀ d, 0≤W d) (a : D → ℂ) :
    dot (mixture K T a W) (reject K T U)=
      ∑ d, weight ((U-a d • (1:Operator I))*CFC.sqrt (W d))/4 := by
  rw [mixture,← Answer.dot_sum]
  exact sum_congr rfl fun d _ => by rw [scalar_as,score k t u (w d)]

omit [DecidableEq L] in
theorem no_click (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I))
    (w : ∀ d, 0≤W d) (a : D → ℂ) :
    dot (mixture K T a W) (reject K T U)=0 ↔ ∀ d, U*W d=a d • W d := by
  rw [model_score k t u w a,sum_eq_zero_iff_of_nonneg (fun d _ =>
    div_nonneg (Tag.weight_nonneg _) (by norm_num))]
  simp only [mem_univ,forall_const]
  exact forall_congr' fun d => by
    rw [div_eq_zero_iff,or_iff_left (by norm_num),Tag.weight_zero,Repeat.gram_kernel,
      Repeat.root_gram (w d),Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,sub_eq_zero]

end ClockFlow.PhaseLaw
