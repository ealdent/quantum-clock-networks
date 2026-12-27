import ClockFlow.SourceSignReduce

/-! The discarded-system notebook sees exactly the imbalance between the two conditional error rates. -/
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

open Interference (reduced target book cross)

def visibility (B : Operator Coherence.Slots) : ℂ :=
  2*∑ i, ∑ j, B (true,i) (false,j)

theorem visibility_mix (p : ℝ) (X Y : Operator Coherence.Slots) :
    visibility (blend p X Y)=p*visibility X+(1-(p:ℂ))*visibility Y := by
  simp only [visibility,blend,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.ofReal_sub,Complex.ofReal_one,sum_add_distrib,← mul_sum]
  ring

theorem visible (s b : Bool) : visibility (reduced (output b s))=sign s := by
  change visibility (book (fun i => sign s • reading true i) (reading false) (seed b))=_
  simp only [visibility,Interference.join,← mul_sum]
  rw [Interference.all_entries,Commands.total,Commands.total,← smul_sum,
    show ∑ i, reading true i=1 from (Interference.reading_ok _).full,
    show ∑ i, reading false i=1 from (Interference.reading_ok _).full,
    conjTranspose_one,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,trace_smul,(seed_ok b).2]
  simp

theorem imbalance (p q : ℝ) : visibility (reduced (noisy p q))=(q:ℂ)-p := by
  simp only [noisy,reduce_mix,visibility_mix,visible,sign,if_true,Bool.false_eq_true,if_false,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

theorem criterion (p q : ℝ) : reduced (noisy p q)=target ↔ p=q := by
  refine ⟨fun h => ?_,fun e => e ▸ invisible q⟩
  have e := imbalance p q
  rw [h,← invisible 0,imbalance] at e
  exact Complex.ofReal_injective (by linear_combination e)

end ClockFlow.SourceSign
