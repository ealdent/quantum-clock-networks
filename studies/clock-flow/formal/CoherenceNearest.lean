import ClockFlow.CoherencePinch

/-! Every statistic against the erased state is reproduced uniformly
against all invariant states. The same transformation preserves charges. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

theorem turn_positive (j : Symmetry J) (e : 0 ≤ E) : 0 ≤ J*E*J := by
  simpa only [j.herm.eq] using ((nonneg_iff_posSemidef.mp e).mul_mul_conjTranspose_same J).nonneg

theorem fair_effect (j : Symmetry J) (e : effect E) : effect (test J E) := by
  have b := turn_positive j (sub_nonneg.mpr e.2)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,j.sq] at b
  have c : 1-J*E*J ≤ 1 := sub_le_self _ (turn_positive j e.1)
  have h : (0:ℝ) ≤ 1/2 := by norm_num
  refine ⟨smul_nonneg h (add_nonneg e.1 b),?_⟩
  apply (smul_le_smul_of_nonneg_left (add_le_add e.2 c) h).trans_eq
  module

theorem nearest (j : Symmetry J) (r : GroundRelation.density R)
    (x : GroundRelation.density X) (k : Commute J X) (E : Operator I) :
    dot R (test J E)-dot X (test J E)=dot R E-dot (erase J R) E := by
  have h : dot (J*R*J) E=dot R (J*E*J) := by
    rw [dot,dot,Matrix.mul_assoc J R J,Matrix.mul_assoc J (R*J) E,
      trace_mul_comm J]
    simp only [Matrix.mul_assoc]
  rw [fair j x k,test_dot,erase_gap,h,mass,r.2,Complex.one_re]
  ring

theorem bounded (r : GroundRelation.density R) (e : effect E) :
    0 ≤ dot R E ∧ dot R E ≤ 1 := by
  refine ⟨Recall.positive_dot r.1.nonneg e.1,?_⟩
  simpa only [mass,r.2,Complex.one_re] using Recall.mass_bound r.1.nonneg e

theorem half_ceiling (j : Symmetry J) (r : GroundRelation.density R) (e : effect E) :
    |dot R E-dot (erase J R) E| ≤ 1/2 := by
  have x := bounded r e
  have y := bounded (turn_density j r) e
  rw [erase_gap,abs_le]
  constructor <;> linarith

end ClockFlow.Coherence
