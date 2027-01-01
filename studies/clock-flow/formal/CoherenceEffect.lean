import ClockFlow.TwinClocks

/-! Compare the acceptance of a projection with its image under a
reflection. The resulting effect is fair for every invariant state. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

def test (J E : Operator I) := (1/2:ℝ) • (E+(1-J*E*J))

theorem rotated (j : Symmetry J) (e : IsStarProjection E) :
    IsStarProjection (J*E*J) := by
  have q := other_sharp e j.unit
  rwa [other,j.herm.eq] at q

theorem effect_test (j : Symmetry J) (e : IsStarProjection E) : effect (test J E) := by
  have b := (rotated j e).one_sub
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  refine ⟨smul_nonneg h (add_nonneg e.nonneg b.nonneg),?_⟩
  apply (smul_le_smul_of_nonneg_left (add_le_add e.le_one b.le_one) h).trans_eq
  module

theorem test_commutes (a : Commute A J) (b : Commute A E) : Commute A (test J E) :=
  (b.add_right ((Commute.one_right A).sub_right ((a.mul_right b).mul_right a))).smul_right _

theorem test_dot (R J E : Operator I) :
    dot R (test J E)=(dot R E+(mass R-dot R (J*E*J)))/2 := by
  rw [test,scale_score,add_score,dot_symm R (1-_),dot_sub,dot_symm 1,dot_max,
    dot_symm (J*E*J)]
  ring

theorem fair (j : Symmetry J) (r : GroundRelation.density R) (k : Commute J R)
    (E : Operator I) : dot R (test J E)=1/2 := by
  have q : dot R (J*E*J)=dot R E := by
    rw [dot,← Matrix.mul_assoc,trace_mul_cycle,k.eq,← Matrix.mul_assoc,
      Matrix.mul_assoc R J J,j.sq,Matrix.mul_one]
    rfl
  rw [test_dot,q,mass,r.2,Complex.one_re]
  ring

end ClockFlow.Coherence
