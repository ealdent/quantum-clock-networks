import ClockFlow.PairedSigns

/-! The questions depend on the two register sizes alone. No
operator from a proposed history appears in either measurement. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def copies (K : L → Operator I) (R : Operator I) := archive K R ⊗ₖ archive K R

theorem scores (a : Tag.complete K) (r : GroundRelation.density R) :
    dot (copies K R) (memory I L)=1/2+common K R/2 ∧
    dot (copies K R) (phase I L)=1/2+cross K R/2 ∧
    dot (copies K R) (joint I L)=1/2+(common K R+cross K R)/4 := by
  have b := duplicate (archive_density a r)
  have t : dot (copies K R) (memory I L)=1/2+common K R/2 := by
    rw [copies,memory,sign_dot b,read_system]
  have u : dot (copies K R) (phase I L)=1/2+cross K R/2 := by
    rw [copies,phase,sign_dot b,read_both K r.1.isHermitian]
  refine ⟨t,u,?_⟩
  rw [joint,scale_score,add_score,t,u]
  ring

theorem screen [Nonempty L] (a : Tag.complete K) (r : GroundRelation.density R) :
    (1/2 < dot (copies K R) (memory I L) ↔ ¬Partition.single K R) ∧
    (1/2 < dot (copies K R) (joint I L) ↔ ¬Partition.staticFit K R) := by
  have p := common_pos K r.1.nonneg
  have q := cross_pos K R
  obtain ⟨t,_,u⟩ := scores a r
  rw [t,u,Partition.two_conditions a r,← memory_zero a r,← phase_zero,
    ← add_eq_zero_iff_of_nonneg p q]
  constructor <;> rw [lt_add_iff_pos_right,div_pos_iff_of_pos_right (by norm_num)] <;>
    exact ⟨fun h => h.ne',fun h => lt_of_le_of_ne (by linarith) (Ne.symm h)⟩

end ClockFlow.Paired
