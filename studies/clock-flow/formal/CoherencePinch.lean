import ClockFlow.CoherenceBoundary

/-! Erase the phase between the two eigenspaces of a reflection.
This operation keeps the original sector and all commuting charges. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

def erase (J R : Operator I) := (1/2:ℝ) • (R+J*R*J)

theorem turn_density (j : Symmetry J) (r : GroundRelation.density R) :
    GroundRelation.density (J*R*J) := by
  refine ⟨?_,?_⟩
  · simpa only [j.herm.eq] using r.1.mul_mul_conjTranspose_same J
  rw [trace_mul_cycle,j.sq,Matrix.one_mul,r.2]

theorem erase_density (j : Symmetry J) (r : GroundRelation.density R) :
    GroundRelation.density (erase J R) := by
  have u := turn_density j r
  refine ⟨nonneg_iff_posSemidef.mp <|
    smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (add_nonneg r.1.nonneg u.1.nonneg),?_⟩
  rw [erase,trace_smul,trace_add,r.2,u.2,Complex.real_smul]
  norm_num

theorem erases (j : Symmetry J) (R : Operator I) : Commute J (erase J R) := by
  rw [erase]
  apply Commute.smul_right
  rw [Commute,SemiconjBy,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,j.sq,Matrix.one_mul,Matrix.mul_assoc (J*R),j.sq,Matrix.mul_one,add_comm]

theorem erase_commutes (a : Commute A J) (b : Commute A R) : Commute A (erase J R) :=
  (b.add_right ((a.mul_right b).mul_right a)).smul_right _

omit [DecidableEq I] in
theorem erase_kernel (a : Commute A J) (b : A*R=0) : A*erase J R=0 := by
  rw [erase,Matrix.mul_smul,Matrix.mul_add,b,← Matrix.mul_assoc,← Matrix.mul_assoc,
    a.eq,Matrix.mul_assoc J A R,b,Matrix.mul_zero,Matrix.zero_mul,zero_add,smul_zero]

omit [DecidableEq I] in
theorem erase_gap (J R E : Operator I) :
    dot R E-dot (erase J R) E=(dot R E-dot (J*R*J) E)/2 := by
  rw [erase,dot_scale,dot_symm (_+_),add_score,dot_symm E,dot_symm E]
  ring

end ClockFlow.Coherence
