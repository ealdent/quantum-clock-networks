import ClockFlow.ShiftMaximum

/-! A first sharp query leaves the state unchanged on average exactly
when it commutes with the state. This can remove all basis-input signals. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U V A B R : Operator I} {i j : I} {e : D → I → ℂ} {u v p : I → ℂ}

def ignored (P R : Operator I) := channel P R+channel (1-P) R

theorem undisturbed {P : Operator I} (p : IsStarProjection P) :
    ignored P R=R ↔ Commute P R := by
  have a : P*(ignored P R)=P*R*P := by
    rw [ignored,channel,channel,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show P*P=P from p.isIdempotentElem,show Pᴴ=P from p.isSelfAdjoint,
      ← Matrix.mul_assoc,← Matrix.mul_assoc P (1-P),p.mul_one_sub_self]
    simp
  have b : ignored P R*P=P*R*P := by
    rw [ignored,channel,channel,Matrix.add_mul,show Pᴴ=P from p.isSelfAdjoint,
      show (1-P)ᴴ=1-P from p.one_sub.isSelfAdjoint,Matrix.mul_assoc _ P P,
      show P*P=P from p.isIdempotentElem,Matrix.mul_assoc _ (1-P) P,p.one_sub_mul_self]
    simp
  constructor
  · intro h
    rw [h] at a b
    exact a.trans b.symm
  intro c
  have k := (Commute.one_left R).sub_left c
  rw [ignored,channel,channel,show Pᴴ=P from p.isSelfAdjoint,
    show (1-P)ᴴ=1-P from p.one_sub.isSelfAdjoint,c.eq,k.eq,
    Matrix.mul_assoc,Matrix.mul_assoc R (1-P),show P*P=P from p.isIdempotentElem,
    show (1-P)*(1-P)=1-P from p.one_sub.isIdempotentElem,← Matrix.mul_add,
    add_sub_cancel,Matrix.mul_one]

theorem basis_quiet {P : Operator I} (p : IsStarProjection P) (u : I → ℂ)
    (a : ignored P (ray j)=ray j) : disagree P (diagonal u) (ray j)=0 := by
  rw [no_mismatch p (ray_density j).1.nonneg]
  have b : diagonal u * ray j=u j • ray j := diag_single u j j
  rw [Matrix.mul_assoc,((undisturbed p).mp a).eq,← Matrix.mul_assoc,b,Matrix.smul_mul,
    Matrix.mul_assoc,b,Matrix.mul_smul,((undisturbed p).mp a).eq]

end ClockFlow.Shifts
