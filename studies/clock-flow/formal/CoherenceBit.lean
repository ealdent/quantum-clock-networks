import ClockFlow.CoherenceScale
import ClockFlow.RecallPlane

/-! On a qubit every mismatch rate is possible with a scalar mismatch
effect and a source invariant under both operations. -/
noncomputable section
namespace ClockFlow.Coherence
open Matrix Finset Conserving Order Repeat
open Answer (dot Symmetry dot_symm dot_sub dot_scale)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {P Q R X U A B J E : Operator I} {K F : L → Operator I} {H : D → Operator I}
variable {m a b t : ℝ}

theorem difference_square (p : IsStarProjection P) (u : U ∈ unitary (Operator I)) :
    gapEffect P (other U P)=(U*P-P*U)ᴴ*(U*P-P*U) := by
  rw [relative_difference u,conjTranspose_mul,conjTranspose_sub,
    show Pᴴ=P from p.isSelfAdjoint,show (other U P)ᴴ=other U P from
      (other_sharp p u).isSelfAdjoint,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,
    before u,Matrix.mul_one,gapEffect]

open Recall (spin spin_proj north north_proj Qubit)

def turn (a b : ℝ) := Answer.reflect (spin a b)

theorem turn_unit (h : a^2+b^2=1) : turn a b ∈ unitary Qubit :=
  (Answer.mirror (spin_proj h)).unit

theorem turn_entries (a b : ℝ) :
    turn a b=!![(a:ℂ),(b:ℂ);(b:ℂ),-(a:ℂ)] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [turn,Answer.reflect,spin,Complex.real_smul] <;> ring

theorem north_entries : north=!![(1:ℂ),0;0,0] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [north,spin]

theorem turn_gap (h : a^2+b^2=1) :
    gapEffect north (other (turn a b) north)=b^2 • (1:Qubit) := by
  rw [difference_square north_proj (turn_unit h)]
  have z : turn a b*north-north*turn a b=!![0,-(b:ℂ);(b:ℂ),0] := by
    rw [turn_entries,north_entries]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  rw [z]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul,pow_two]

def mixedBit : Qubit := (1/2:ℝ) • (1:Qubit)

theorem mixed_ok : GroundRelation.density mixedBit := by
  refine ⟨nonneg_iff_posSemidef.mp (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one),?_⟩
  rw [mixedBit,trace_smul,trace_one,Complex.real_smul]
  norm_num

theorem mixed_still (A : Qubit) : Commute A mixedBit :=
  (Commute.one_right A).smul_right _

end ClockFlow.Coherence
