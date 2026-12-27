import ClockFlow.AnswerForm

/-! Reflection through a sharp question. Its odd part is the part of
the other question that changes sign under this reflection. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

structure Symmetry (U : Operator I) : Prop where
  herm : U.IsHermitian
  sq : U*U=1

theorem mirror (p : IsStarProjection P) : Symmetry (reflect P) := by
  constructor
  · rw [IsHermitian,reflect,conjTranspose_sub,conjTranspose_smul,
      show Pᴴ=P from p.isSelfAdjoint,star_trivial,conjTranspose_one]
  rw [reflect,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,show P*P=P from p.isIdempotentElem,two_smul,two_smul]
  abel

theorem reflect_commutes : Commute (reflect P) F ↔ Commute P F := by
  rw [Commute,Commute,SemiconjBy,SemiconjBy,reflect,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,sub_left_inj,Matrix.smul_mul,Matrix.mul_smul]
  exact smul_right_inj two_ne_zero

theorem Symmetry.unit (u : Symmetry U) : U ∈ unitary (Operator I) := by
  apply unitary.mem_iff.mpr
  change Uᴴ*U=1 ∧ U*Uᴴ=1
  rw [u.herm.eq,u.sq]
  exact ⟨rfl,rfl⟩

theorem Symmetry.odd_herm (u : Symmetry U) (f : F.IsHermitian) :
    (oddPart U F).IsHermitian := by
  rw [IsHermitian,oddPart,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    f.eq,u.herm.eq,Matrix.mul_assoc]

theorem Symmetry.anti (u : Symmetry U) (F : Operator I) :
    U * oddPart U F= -(oddPart U F * U) := by
  rw [oddPart,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    u.sq,Matrix.one_mul,Matrix.mul_assoc (U*F),u.sq,Matrix.mul_one,neg_sub]

theorem Symmetry.compatible (u : Symmetry U) :
    oddPart U F=0 ↔ Commute U F := by
  rw [oddPart,sub_eq_zero]
  constructor
  · intro t
    exact (fixed u.unit).mp (by rwa [channel,u.herm.eq,eq_comm])
  intro a
  rw [a.eq,Matrix.mul_assoc,u.sq,Matrix.mul_one]

end ClockFlow.Answer
