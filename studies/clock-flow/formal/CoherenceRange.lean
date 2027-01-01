import ClockFlow.CoherenceEffect

/-! A normalized archive is isometric. The range projection and the
compression of a reflection determine the probability of the joint test. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}

def rangeTest (K : L → Operator I) := stack K*(stack K)ᴴ

omit [DecidableEq L] in
theorem isometry (k : Tag.complete K) : (stack K)ᴴ*stack K=1 :=
  (stack_gram K).trans k

omit [DecidableEq L] in
theorem range_sharp (k : Tag.complete K) : IsStarProjection (rangeTest K) := by
  constructor
  · change rangeTest K*rangeTest K=_
    rw [rangeTest,← Matrix.mul_assoc,Matrix.mul_assoc _ (stack K)ᴴ,isometry k,Matrix.mul_one]
  change (rangeTest K)ᴴ=_
  rw [rangeTest,conjTranspose_mul,conjTranspose_conjTranspose]

omit [DecidableEq I] [DecidableEq L] in
theorem compress (K : L → Operator I) (R : Operator I) (E : Operator (I × L)) :
    dot (archive K R) E=dot R ((stack K)ᴴ*E*stack K) := by
  rw [dot,dot,archive,Matrix.mul_assoc (_*R),trace_mul_cycle,trace_mul_comm]

omit [DecidableEq L] in
theorem accepts_all (k : Tag.complete K) (R : Operator I) :
    dot (archive K R) (rangeTest K)=mass R := by
  rw [compress,rangeTest,← Matrix.mul_assoc,isometry k,Matrix.one_mul,isometry k,dot_max]

omit [DecidableEq L] [DecidableEq I] in
theorem accepts_rotated (K : L → Operator I) (R : Operator I) (T : Operator (I × L)) :
    dot (archive K R) (T*rangeTest K*T)=
      dot R (((stack K)ᴴ*T*stack K)*((stack K)ᴴ*T*stack K)) := by
  rw [compress,rangeTest]
  simp only [Matrix.mul_assoc]

theorem archive_chance (k : Tag.complete K) (r : GroundRelation.density R)
    (T : Operator (I × L)) :
    dot (archive K R) (test T (rangeTest K))=
      1-dot R (((stack K)ᴴ*T*stack K)*((stack K)ᴴ*T*stack K))/2 := by
  rw [test_dot,accepts_all k,accepts_rotated,mass,mass,r.2,(archive_density k r).2,Complex.one_re]
  ring

end ClockFlow.Coherence
