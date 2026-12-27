import ClockFlow.PhaseDiskSupport

/-! Weighted sums of pairwise anticommuting directions square to scalars on the occupied subspace. -/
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

def form (F : G → Operator I) (x : G → ℝ) := ∑ i, x i • F i

def size (x : G → ℝ) := ∑ i, x i^2

theorem herm (f : directions F R) (x : G → ℝ) : (form F x).IsHermitian := by
  rw [IsHermitian,form,conjTranspose_sum]
  exact sum_congr rfl fun i _ => by rw [conjTranspose_smul,star_trivial,(f.1 i).herm.eq]

theorem pair (f : directions F R) (x : G → ℝ) (j : G) :
    (F j*form F x + form F x*F j)*R=(2*x j) • R := by
  classical
  rw [form,Matrix.mul_sum,Matrix.sum_mul,← sum_add_distrib,Matrix.sum_mul,sum_eq_single j]
  · rw [Matrix.mul_smul,Matrix.smul_mul,(f.1 j).sq,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul]
    module
  · intro i _ n
    rw [Matrix.mul_smul,Matrix.smul_mul,← smul_add,Matrix.smul_mul,f.2 j i n.symm,smul_zero]
  simp

theorem square (f : directions F R) (x : G → ℝ) :
    form F x*form F x*R=size x • R := by
  have v : (form F x*form F x + form F x*form F x)*R=(2*size x) • R := by
    have a : (form F x*form F x + form F x*form F x)*R=
        ∑ i, x i • ((F i*form F x+form F x*F i)*R) := by
      conv_lhs =>
        lhs
        lhs
        lhs
        rw [form]
      conv_lhs =>
        lhs
        rhs
        rhs
        rw [form]
      rw [Matrix.sum_mul,Matrix.mul_sum,← sum_add_distrib,Matrix.sum_mul]
      exact sum_congr rfl fun i _ => by
        rw [Matrix.smul_mul,Matrix.mul_smul,← smul_add,Matrix.smul_mul]
    rw [a,size,mul_sum,Finset.sum_smul]
    exact sum_congr rfl fun i _ => by rw [pair f]; module
  rw [Matrix.add_mul] at v
  linear_combination (norm:=module) (1/2:ℝ) • v

end ClockFlow.PhaseDisk
