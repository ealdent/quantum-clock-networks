import ClockFlow.PhaseDiskSupport

/-! For a Hermitian involution the projection error depends only on the real part of the assigned phase. -/
noncomputable section
namespace ClockFlow.PhaseDisk
open Matrix Finset Conserving
open Order (archive)
open Tag (complete weight)
open Answer (dot dot_symm dot_scale dot_sum Symmetry)
open Recall (mass dot_max add_score scale_score)
open PhaseLaw (mixture reject)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D G : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  [Fintype D] [Fintype G] {R A B X Y U V : Operator I}
  {K T : L → Operator I} {z : ℂ} {W : D → Operator I} {a : D → ℂ}
  {F : G → Operator I} {Z : G → D → ℂ}

theorem gram (u : Symmetry U) (h : ‖z‖=1) :
    (U-z • (1:Operator I))ᴴ*(U-z • (1:Operator I))=
      (1+1)-((2:ℝ)*z.re) • U := by
  have e : star z*z=1 := by
    rw [← starRingEnd_apply,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      h,one_pow,Complex.ofReal_one]
  have m : ((2:ℝ)*z.re) • U=z • U + star z • U := by
    ext i j : 1
    simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,← add_mul]
    rw [← starRingEnd_apply,Complex.add_conj]
  rw [m,conjTranspose_sub,u.herm.eq,conjTranspose_smul,conjTranspose_one,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,u.sq,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.one_mul,smul_smul,e,one_smul]
  abel

theorem factor (r : 0≤R) (X : Operator I) :
    weight (X*CFC.sqrt R)=dot R (Xᴴ*X) := by
  rw [weight,dot,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Xᴴ,
    trace_mul_cycle,Repeat.root_gram r]

theorem single (u : Symmetry U) (h : ‖z‖=1) (r : 0≤R) :
    weight ((U-z • (1:Operator I))*CFC.sqrt R)/4=(mass R-z.re*dot R U)/2 := by
  rw [factor r,gram u h,dot_symm,Answer.dot_sub,dot_symm,add_score,dot_max,
    dot_scale,dot_symm U]
  ring

def bias (U : Operator I) (a : D → ℂ) (W : D → Operator I) :=
  ∑ d, (a d).re * dot (W d) U

omit [DecidableEq L] in
theorem rate (k : complete K) (t : complete T) (u : Symmetry U)
    (w : ∀ d, 0≤W d) (b : ∑ d, W d=R) (r : GroundRelation.density R) (h : ∀ d, ‖a d‖=1) :
    dot (mixture K T a W) (reject K T U)=(1-bias U a W)/2 := by
  rw [PhaseLaw.model_score k t u.unit w a]
  simp_rw [fun d => single u (h d) (w d)]
  rw [← sum_div,sum_sub_distrib]
  have v : ∑ d, mass (W d)=1 := by
    simp only [mass,← Complex.re_sum,← trace_sum,b,r.2,Complex.one_re]
  rw [v]
  rfl

end ClockFlow.PhaseDisk
