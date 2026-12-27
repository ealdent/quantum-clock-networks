import ClockFlow.RecallCauchy
import ClockFlow.RecallPositive

/-! A checked branch and its square-root reconstruction are two
possibly subnormalized states. Keep the shift of their total mass. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Tag Answer
open Conserving (Operator)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}

theorem score_norm (a : effect A) (M : Operator I) :
    weight (A*M) ≤ pairing M (A*M) := by
  rw [← diagonal_pair,move (nonneg_iff_posSemidef.mp a.1).isHermitian,← Matrix.mul_assoc]
  exact monotone_pair (below a) _

theorem small_sign (a : effect A) (M : Operator I) : weight (reflect A*M) ≤ weight M := by
  rw [reflect,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
  have h := square (A*M) M 2 1
  rw [one_smul,symmetric _ M] at h
  linarith [score_norm a M]

theorem reflect_pair (A M : Operator I) :
    pairing M (reflect A*M)=2*dot (M*Mᴴ) A-weight M := by
  rw [reflect,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,difference,scaled,
    diagonal_pair,evaluate]

theorem cross_cancel (a : A.IsHermitian) (M N : Operator I) :
    pairing (M+N) (reflect A*(M-N))=
      pairing M (reflect A*M)-pairing N (reflect A*N) := by
  have h : (reflect A).IsHermitian := by
    simp only [IsHermitian,reflect,conjTranspose_sub,conjTranspose_smul,
      conjTranspose_one,star_trivial,a.eq]
  rw [Matrix.mul_sub,difference,symmetric,symmetric (M+N),
    together,together,move h,move h,symmetric (reflect A*N) M,move h]
  ring

theorem sign_bound (a : effect A) (M N : Operator I) :
    (2*(dot (M*Mᴴ) A-dot (N*Nᴴ) A)-(weight M-weight N))^2 ≤
      (weight M+weight N)^2-4*pairing M N^2 := by
  have n := (cauchy (M+N) (reflect A*(M-N))).trans
    (mul_le_mul_of_nonneg_left (small_sign a _) (weight_nonneg _))
  rw [cross_cancel (nonneg_iff_posSemidef.mp a.1).isHermitian,reflect_pair,
    reflect_pair,sum_difference] at n
  convert n using 2
  ring

end ClockFlow.Recall
