import ClockFlow.PairedAlternative

/-! Two individually representable inputs have an equal mixture with
no single sharp fit. The system is the same qubit throughout. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

open Repeat
open Recall (spin spin_proj north north_proj north_part)
open Coherence (mixedBit mixed_ok)

def transverse := spin 0 1
def sample := sequence north transverse
def input (a : Bool) := bit transverse a
def observed := archive sample mixedBit

theorem transverse_ok : IsStarProjection transverse := spin_proj (by norm_num)

theorem sample_ok : Tag.complete sample := sequence_ok north_proj transverse_ok

theorem input_ok (a : Bool) : GroundRelation.density (input a) := by
  refine ⟨nonneg_iff_posSemidef.mp (Twin.sharp_bit transverse_ok a).nonneg,?_⟩
  cases a <;> norm_num [input,bit_yes,bit_no,transverse,spin,Matrix.trace,Fin.sum_univ_two]

theorem combine : mixedBit=Coherence.blend (1/2) (input true) (input false) := by
  rw [Coherence.blend,input,input,bit_yes,bit_no,show (1:ℝ)-1/2=1/2 by norm_num,
    ← smul_add,add_sub_cancel]
  rfl

theorem fitted (a : Bool) : Partition.single sample (input a) :=
  known north_proj transverse_ok a

theorem same_output (a : Bool) :
    Partition.branch sample mixedBit (a,true)=(1/4:ℝ) • north := by
  have x : north*input a*north=(1/2:ℝ) • north := by
    have t : north*transverse*north=(1/2:ℝ) • north := by
      simpa only [transverse,add_zero] using north_part 0 1
    cases a
    · rw [input,bit_no,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,t,
        show north*north=north from north_proj.isIdempotentElem]
      module
    exact t
  have q := Twin.sharp_bit transverse_ok a
  change channel (north*1*input a) mixedBit=_
  rw [channel,Matrix.mul_one,mixedBit,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    conjTranspose_mul,show (input a)ᴴ=input a from q.isSelfAdjoint,
    show northᴴ=north from north_proj.isSelfAdjoint,← Matrix.mul_assoc,
    Matrix.mul_assoc north (input a),show input a * input a=input a from q.isIdempotentElem,x]
  module

theorem no_fit : ¬Partition.single sample mixedBit := by
  intro h
  have z := (Partition.retained_iff sample_ok mixed_ok).mp h (true,true) (false,true)
    (by decide)
  rw [same_output,same_output,Matrix.smul_mul,Matrix.mul_smul,
    show north*north=north from north_proj.isIdempotentElem] at z
  have e := congrArg (fun T : Recall.Qubit => T 0 0) z
  norm_num [north,spin,Complex.real_smul] at e

end ClockFlow.Paired
