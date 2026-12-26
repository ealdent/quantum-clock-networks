import ClockFlow.TagVector

/-! A matched pair is stationary at zero total charge with the
opposite charge on its reference. Conserving branches preserve this sector. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}
variable [DecidableEq I] [DecidableEq J]

def balance (A : Operator I) (B : Operator J) :=
  A ⊗ₖ (1:Operator J) - (1:Operator I) ⊗ₖ Bᵀ

theorem zero_sector (h : A*M=M*G) : balance A G * ket M=0 := by
  have r := ket_product A 1 M
  rw [transpose_one,Matrix.mul_one] at r
  rw [balance,Matrix.sub_mul,r,ket_product,Matrix.one_mul,h,sub_self]

omit [Fintype I] [Fintype J] in
theorem balance_herm (a : A.IsHermitian) (g : G.IsHermitian) :
    (balance A G).IsHermitian := by
  have t : (Gᵀ)ᴴ=Gᵀ := congrArg Matrix.transpose g.eq
  rw [IsHermitian,balance,conjTranspose_sub,conjTranspose_kronecker,conjTranspose_kronecker,
    conjTranspose_one,conjTranspose_one,t,a.eq]

theorem stationary (a : A.IsHermitian) (g : G.IsHermitian) (h : A*M=M*G) :
    balance A G * state M=0 ∧ state M * balance A G=0 := by
  have l : balance A G * state M=0 := by
    rw [state,← Matrix.mul_assoc,zero_sector h,Matrix.zero_mul]
  have r := congrArg Matrix.conjTranspose l
  have k : (state M)ᴴ=state M := (isHermitian_mul_conjTranspose_self (ket M)).eq
  rw [conjTranspose_mul,k,(balance_herm a g).eq,conjTranspose_zero] at r
  exact ⟨l,r⟩

omit [DecidableEq I] [DecidableEq J] in
theorem preserve_pair (h : A*M=M*G) (x : Commute A X) :
    A*(X*M)=X*M*G := by
  rw [← Matrix.mul_assoc,x.eq,Matrix.mul_assoc,h,Matrix.mul_assoc]

theorem preserve_charge (x : Commute A X) (y : Commute G Q) :
    Commute (balance A G) (X ⊗ₖ Qᵀ) := by
  have k : Gᵀ*Qᵀ=Qᵀ*Gᵀ := by rw [← Matrix.transpose_mul,← Matrix.transpose_mul,y.eq]
  rw [Commute,SemiconjBy,balance,Matrix.sub_mul,Matrix.mul_sub,
    ← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one,x.eq,k]

end ClockFlow.Tag
