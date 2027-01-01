import ClockFlow.MirrorComplete

/-! Both orders measured with equal weight have a different optimal mean. The best worst-case error is unchanged. -/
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

variable {t : ℝ}

theorem swap (h : region p q r) : region q p r :=
  ⟨h.2.1,h.1,by rw [mul_comm q p,mul_comm (1-q^2)]; exact h.2.2⟩

theorem four_mean (h : region (bias a) (bias b) (bias c))
    (k : region (bias a) (bias b) (bias t)) : 7/32≤(a+b+c+t)/4 := by
  nlinarith [guarantee h,guarantee k,sq_nonneg (a+b-3/4)]

theorem four_optimum (d : GroundRelation.density R) (u : U ∈ unitary (Operator I))
    (v : V ∈ unitary (Operator I)) (h : Commute U R) (k : Commute V R)
    (n : (U*V+V*U)*R=0) :
    ∃ D F : Operator Bool, D ∈ unitary (Operator Bool) ∧ F ∈ unitary (Operator Bool) ∧
      error U (hidden U D) (source R)=3/8 ∧ error V (hidden V F) (source R)=3/8 ∧
      error (U*V) (hidden U D*hidden V F) (source R)=1/16 ∧
      error (V*U) (hidden V F*hidden U D) (source R)=1/16 := by
  have e : region (bias (3/8)) (bias (3/8)) (bias (1/16)) := by norm_num [bias,region]
  exact four d u v h k n e e

theorem four_worst (d : GroundRelation.density R) (u : U ∈ unitary (Operator I))
    (v : V ∈ unitary (Operator I)) (h : Commute U R) (k : Commute V R)
    (n : (U*V+V*U)*R=0) :
    ∃ D F : Operator Bool, D ∈ unitary (Operator Bool) ∧ F ∈ unitary (Operator Bool) ∧
      error U (hidden U D) (source R)=1/4 ∧ error V (hidden V F) (source R)=1/4 ∧
      error (U*V) (hidden U D*hidden V F) (source R)=1/4 ∧
      error (V*U) (hidden V F*hidden U D) (source R)=1/4 :=
  four d u v h k n optimum optimum

end ClockFlow.MirrorRegion
