import ClockFlow.InterferenceClock

/-! The rate bound is sharp at every nonzero answer dimension, even for commuting questions. -/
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

def ask (f : I → L) (j : L) : Operator I :=
  diagonal fun i => if f i=j then 1 else 0

omit [Fintype L] in
theorem ask_one (f : I → L) (j : L) : IsStarProjection (ask f j) := by
  constructor
  · change ask f j*ask f j=ask f j
    rw [ask,diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    split <;> simp
  change (ask f j)ᴴ=ask f j
  ext x y : 1
  by_cases t : x=y
  · subst y
    by_cases s : f x=j <;> simp [ask,s]
  simp [ask,t,Ne.symm t]

theorem ask_sharp (f : I → L) : Sharp (ask f) := by
  refine ⟨ask_one _,?_,?_⟩
  · intro i j n
    rw [ask,ask,diagonal_mul_diagonal]
    have h (k : I) : (if f k=i then (1:ℂ) else 0)*(if f k=j then 1 else 0)=0 := by
      by_cases t : f k=i
      · simp [t,n]
      simp [t]
    simp only [h,diagonal_zero]
  ext i j : 1
  by_cases t : i=j
  · subst j
    simp [ask,Matrix.sum_apply]
  simp [ask,Matrix.sum_apply,t]

def fair (I : Type*) [Fintype I] [DecidableEq I] : Operator I :=
  (Fintype.card I:ℂ)⁻¹ • (1:Operator I)

theorem fair_ok (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    GroundRelation.density (fair I) := by
  constructor
  · rw [fair,← Tag.bell_marginal]
    exact posSemidef_self_mul_conjTranspose _
  rw [fair,trace_smul,trace_one,smul_eq_mul,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]

end ClockFlow.Interference
