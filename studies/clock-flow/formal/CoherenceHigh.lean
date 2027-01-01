import ClockFlow.CoherenceBit

/-! For every positive rate up to certainty, one binary effect realizes
the full upper bound against every diagonal alternative simultaneously. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}
variable {m a b t : ℝ}

open Recall (spin north north_proj Qubit)

theorem high (m : ℝ) (small : 0<m) (large : m≤1) :
    ∃ U : Qubit, U ∈ unitary Qubit ∧ channel U mixedBit=mixedBit ∧
      disagree north U mixedBit=m ∧
      ∃ T : Operator (Fin 2 × Slots), effect T ∧
        dot (archive (actual north U) mixedBit) T=1/2+Real.sqrt (m*(2-m))/2 ∧
        ∀ Y, GroundRelation.density Y → Commute (system north) Y → dot Y T=1/2 := by
  have q : (Real.sqrt (1-m))^2+(Real.sqrt m)^2=1 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr large),Real.sq_sqrt small.le]
    ring
  have h := turn_gap q
  rw [Real.sq_sqrt small.le] at h
  have u := turn_unit q
  refine ⟨_,u,(fixed u).mpr (mixed_still _),homogeneous mixed_ok north_proj u h,?_⟩
  have b : 0<m*(2-m) := mul_pos small (by linarith)
  exact ⟨_,beyond north_proj u mixed_ok h (Real.sq_sqrt b.le) (Real.sqrt_pos.mpr b).ne'⟩

end ClockFlow.Coherence
