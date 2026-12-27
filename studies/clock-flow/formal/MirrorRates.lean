import ClockFlow.MirrorFlag

/-! The observed bias is a diagonal entry of a two-dimensional unitary. Product reversal supplies the minus sign. -/
noncomputable section
namespace ClockFlow.MirrorRegion
open Matrix Finset Conserving
open Order (archive)
open Tag (weight complete balance ket)
open Recall (pairing symmetric diagonal_pair scaled difference sub_value sum_value)
open MirrorOrder (here error rival)
open Separated (remote)
open Unseen (forget)
open scoped ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {K T : L → Operator I}
  {S : Operator (I × J)} {U V R A B X Y M N P : Operator I} {C E : Operator J}
  {p q r a b c : ℝ}
variable {D F : Operator Bool}

theorem term (r : GroundRelation.density R) (h : Commute U R) (D : Operator Bool) :
    forget (remote I (hidden U D)*source R)=D false false • (U*R) := by
  rw [source,traced,corner,(sqrt_commutes r.1 h.symm).eq,Matrix.mul_assoc,Repeat.root_gram r.1.nonneg]

theorem single (r : GroundRelation.density R) (u : U ∈ unitary (Operator I)) (h : Commute U R)
    (d : D ∈ unitary (Operator Bool)) :
    bias (error U (hidden U D) (source R))=(D false false).re := by
  rw [from_cross (source_ok r).1 u (valid u d),term r h,trace_law u r]

theorem product (r : GroundRelation.density R)
    (u : U ∈ unitary (Operator I)) (v : V ∈ unitary (Operator I))
    (h : Commute U R) (k : Commute V R) (n : (U*V+V*U)*R=0)
    (d : D ∈ unitary (Operator Bool)) (f : F ∈ unitary (Operator Bool)) :
    bias (error (U*V) (hidden U D*hidden V F) (source R))= -((D*F) false false).re := by
  have l := (unitary _).mul_mem u v
  rw [Matrix.add_mul,add_eq_zero_iff_eq_neg'] at n
  rw [from_cross (source_ok r).1 l ((unitary _).mul_mem (valid u d) (valid v f)),
    combine,term r (k.mul_left h),n,smul_neg,← neg_smul,trace_law l r,Complex.neg_re]

theorem stationary (a : A.IsHermitian) (h : Commute A R) (r : GroundRelation.density R) :
    balance A (here Bool A)*source R=0 ∧ source R*balance A (here Bool A)=0 := by
  have y : (here Bool A).IsHermitian := by rw [IsHermitian,MirrorOrder.adj,a.eq]
  apply Tag.stationary a y
  have z := (sqrt_commutes r.1 h.symm).symm.eq
  ext i ⟨j,b⟩ : 1
  have w := congrFun (congrFun z i) j
  cases b <;> simp [Matrix.mul_apply,flag,here,Fintype.sum_prod_type,kroneckerMap_apply]
  exact w

theorem conserving (h : Commute A U) (D : Operator Bool) :
    Commute (balance A (here Bool A)) (remote I (hidden U D)) := by
  have x : Commute (here Bool A) (U ⊗ₖ Dᵀ) := by
    rw [Commute,SemiconjBy,here,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,h.eq]
  have t := Tag.preserve_charge (Commute.one_right A) x
  exact t

end ClockFlow.MirrorRegion
