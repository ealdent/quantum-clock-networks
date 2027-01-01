import ClockFlow.CoherenceHigh

/-! Mixing an invariant source with a source of certain disagreement
scales the largest uniform gap by the weight of the latter. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}
variable {m a b t : ℝ}

def blend (m : ℝ) (A B : Operator I) := m • A + (1-m) • B

theorem blend_ok (s : 0≤m) (t : m≤1) (a : GroundRelation.density A)
    (b : GroundRelation.density B) : GroundRelation.density (blend m A B) := by
  refine ⟨nonneg_iff_posSemidef.mp (add_nonneg (smul_nonneg s a.1.nonneg)
    (smul_nonneg (sub_nonneg.mpr t) b.1.nonneg)),?_⟩
  rw [blend,trace_add,trace_smul,trace_smul,a.2,b.2,Complex.real_smul,Complex.real_smul]
  push_cast
  ring

omit [DecidableEq I] in
theorem blend_comm (x : Commute X A) (y : Commute X B) (m : ℝ) :
    Commute X (blend m A B) := (x.smul_right _).add_right (y.smul_right _)

omit [DecidableEq I] in
theorem blend_score (m : ℝ) (A B E : Operator I) :
    dot (blend m A B) E=m*dot A E+(1-m)*dot B E := by
  rw [blend,dot_symm,add_score,scale_score,scale_score,dot_symm E,dot_symm E]

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem blend_lift (K : L → Operator I) (m : ℝ) (A B : Operator I) :
    archive K (blend m A B)=blend m (archive K A) (archive K B) := by
  simp only [archive,blend,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul]

theorem blend_gap (p : IsStarProjection P) (u : U ∈ unitary (Operator I))
    (s : 0≤m) (t : m≤1) (a : GroundRelation.density A) (b : GroundRelation.density B)
    (x : disagree P U A=1) (y : disagree P U B=0) :
    disagree P U (blend m A B)=m := by
  rw [static_reading p u (blend_ok s t a b).1.nonneg,blend_score,
    ← static_reading p u a.1.nonneg,← static_reading p u b.1.nonneg,x,y]
  ring

theorem blend_limit (j : Symmetry J) (s : 0≤m) (a : GroundRelation.density A)
    (B : Operator I) (e : effect E) :
    |dot (blend m A B) E-dot (blend m (erase J A) B) E|≤m/2 := by
  rw [blend_score,blend_score,add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg s]
  exact (mul_le_mul_of_nonneg_left (half_ceiling j a e) s).trans_eq (by ring)

end ClockFlow.Coherence
