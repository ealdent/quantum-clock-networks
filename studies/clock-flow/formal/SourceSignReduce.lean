import ClockFlow.SourceSignNoise

/-! Every symmetric sign-error rate is invisible on the command and notebook alone. -/
noncomputable section
namespace ClockFlow.SourceSign
open Matrix Finset Conserving
open Order (archive archive_density)
open Coherence (blend superpose actual copy system witness)
open Commands (total)
open Partition (Sharp)
open Interference (reading proposed Answers)
open Shifts
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U : Operator I} {K T : L → Operator I} {z : ℂ}

open Interference (reduced target)

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem reduce_mix (t : ℝ) (X Y : Operator (I × L)) :
    reduced (blend t X Y)=blend t (reduced X) (reduced Y) := by
  ext a b : 1
  simp only [blend,reduced,Unseen.block,of_apply,Matrix.add_apply,Matrix.smul_apply,
    trace,diag_apply,sum_add_distrib,smul_sum]

def reversed := blend (1/2) (output true false) (output false true)

theorem correct_book : reduced fixed=target := rfl

theorem both :
    blend (1/2) fixed reversed=blend (1/2) (archive (answer true) mixture)
      (archive (answer false) mixture) := by
  rw [reconstruction,initial,Coherence.blend_lift,Coherence.blend_lift]
  unfold reversed output blend
  module

theorem reverse_book : reduced reversed=target := by
  have z := congrArg reduced both
  rw [reduce_mix,reduce_mix,correct_book,books,books,← Interference.average] at z
  unfold blend at z
  linear_combination (norm:=module) (2:ℝ) • z

theorem vary (p : ℝ) : noisy p p=blend p reversed fixed := by
  rw [noisy,reversed,reconstruction]
  unfold output blend
  module

theorem invisible (p : ℝ) : reduced (noisy p p)=target := by
  rw [vary,reduce_mix,reverse_book,correct_book,blend]
  module

end ClockFlow.SourceSign
