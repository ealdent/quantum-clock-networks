import ClockFlow.PairedMarginals

/-! A fixed amplitude table fails the single sharp test on a mixed
input. Sharing one classical choice between two copies hides that failure
while preserving every single-archive statistic. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

open Coherence (blend blend_score mixedBit mixed_ok)
abbrev Cell := Fin 2 × Bool × Bool

def one (a : Bool) := archive sample (input a)
def related := correlated (one true) (one false)

theorem mixed_output : observed=blend (1/2) (one true) (one false) := by
  rw [observed,combine,Coherence.blend_lift]
  rfl

theorem one_ok (a : Bool) : GroundRelation.density (one a) :=
  archive_density sample_ok (input_ok a)

theorem no_fixed_linear (F : Operator Cell) (m : ℝ) (u : ∀ a, dot (one a) F≤m) :
    dot observed F≤m := by
  rw [mixed_output,blend_score]
  linarith [u true,u false]

theorem fair_one (a : Bool) : dot (one a ⊗ₖ one a) (memory (Fin 2) (Bool × Bool))=1/2 := by
  change dot (copies sample (input a)) _=_
  rw [(scores sample_ok (input_ok a)).1,(memory_zero sample_ok (input_ok a)).mpr (fitted a),
    zero_div,add_zero]

theorem related_input : related=pairRecord sample (correlated (input true) (input false)) :=
  (correlated_record _ _ _).symm

theorem related_ok : GroundRelation.density related := correlation_ok (one_ok _) (one_ok _)

theorem same_local (F : Operator Cell) :
    dot related (F ⊗ₖ (1:Operator Cell))=dot observed F ∧
    dot related ((1:Operator Cell) ⊗ₖ F)=dot observed F := by
  rw [mixed_output]
  exact local_mixture (one_ok true) (one_ok false) F

theorem difference :
    dot related (memory (Fin 2) (Bool × Bool))=1/2 ∧
    1/2 < dot (observed ⊗ₖ observed) (memory (Fin 2) (Bool × Bool)) := by
  refine ⟨?_,(screen sample_ok mixed_ok).1.mpr no_fit⟩
  rw [related,correlated,blend_score,fair_one,fair_one]
  norm_num

end ClockFlow.Paired
