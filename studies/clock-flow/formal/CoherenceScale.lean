import ClockFlow.CoherenceAngle

/-! Center and rescale the range test to attain the upper bound
simultaneously against every invariant density. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}
variable {m a b t : ℝ}

def amplified (J E : Operator I) (t : ℝ) := fromSign (t⁻¹ • (E-J*E*J))

theorem amplified_effect (j : Symmetry J) (e : IsStarProjection E)
    (h : E*(J*E*J)*E=a • E) (q : t^2=1-a) (n : t≠0) :
    effect (amplified J E t) := by
  have k := rotated j e
  have b := difference_cubic e k h (reverse_transfer J h)
  rw [← q] at b
  apply usable _ (scaled_cubic b n)
  simp only [IsHermitian,conjTranspose_smul,star_trivial,conjTranspose_sub,
    show Eᴴ=E from e.isSelfAdjoint,show (J*E*J)ᴴ=J*E*J from k.isSelfAdjoint]

theorem amplified_here (j : Commute A J) (e : Commute A E) (t : ℝ) :
    Commute A (amplified J E t) :=
  ((Commute.one_right A).add_right
    ((e.sub_right ((j.mul_right e).mul_right j)).smul_right _)).smul_right _

theorem amplified_dot (r : GroundRelation.density R) (J E : Operator I) (t : ℝ) :
    dot R (amplified J E t)=1/2 + t⁻¹ * (dot R (test J E)-1/2) := by
  rw [amplified,fromSign,scale_score,add_score,scale_score,dot_symm R (_-_),
    dot_sub,dot_symm E,dot_symm (J*E*J),dot_max,test_dot,mass,r.2,Complex.one_re]
  ring

theorem beyond (p : IsStarProjection P) (u : U ∈ unitary (Operator I))
    (r : GroundRelation.density R) (h : gapEffect P (other U P)=m • (1:Operator I))
    (d : t^2=m*(2-m)) (n : t≠0) :
    let T := amplified (Answer.reflect (system P)) (rangeTest (actual P U)) t
    effect T ∧ dot (archive (actual P U) R) T=1/2+t/2 ∧
      ∀ Y, GroundRelation.density Y → Commute (system P) Y → dot Y T=1/2 := by
  have j := Answer.mirror (system_sharp p)
  have k := actual_ok p u
  have z : t^2=1-(1-m)^2 := by linarith
  refine ⟨amplified_effect j (range_sharp k) (constant_angle p u h) z n,?_,?_⟩
  · rw [amplified_dot (archive_density k r)]
    change 1/2 + t⁻¹ * (dot (archive (actual P U) R) (witness P U)-1/2)=_
    rw [probability p u r,h,show (1:Operator I)-m • 1=(1-m) • 1 by rw [sub_smul,one_smul],
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,← sq,scale_score,dot_max,
      mass,r.2,Complex.one_re,show (1-m)^2=1-t^2 by linarith]
    field_simp
    ring
  intro Y y c
  rw [amplified_dot y,fair j y (Answer.reflect_commutes.mpr c),sub_self,mul_zero,add_zero]

end ClockFlow.Coherence
