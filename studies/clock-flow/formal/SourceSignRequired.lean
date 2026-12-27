import ClockFlow.SourceSignInverse

/-! The exact classically correlated sign assignment, and the limit of an independent sign. -/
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

theorem formula : fixed=model ((1/2:ℝ) • input) ((1/2:ℝ) • upper) := by
  rw [reconstruction,blend,show (1:ℝ)-1/2=1/2 by norm_num,model,read,read]
  simp only [archive,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem only (X Y : Operator Cell) :
    model X Y=fixed ↔ X=(1/2:ℝ) • input ∧ Y=(1/2:ℝ) • upper := by
  rw [formula,injective]

theorem independent (p : ℝ) :
    model (p • mixture) ((1-p) • mixture)=
      blend p (archive (answer true) mixture) (archive (answer false) mixture) := by
  simp only [model,read,archive,blend,Matrix.mul_smul,Matrix.smul_mul]

theorem fair (b : Bool) : Answer.dot (archive (answer b) mixture) (witness question first)=1/2 := by
  have c : Commute question mixture := (undisturbed (symmetric_sharp _ _)).mp mix_quiet
  have t (i : Coherence.Slots) : Commute question (answer b i) := by
    unfold answer signed superpose
    split
    · exact ((Twin.decoded_commutes _ true _).smul_right _).smul_right _
    exact (Twin.decoded_commutes _ false _).smul_right _
  exact Coherence.internal.2.2.2.2 _ (archive_density (complete b) mix_density)
    (Coherence.archive_commutes (symmetric_sharp _ _).isSelfAdjoint t c)

theorem independent_rate (p : ℝ) :
    Answer.dot (model (p • mixture) ((1-p) • mixture)) (witness question first)=1/2 := by
  rw [independent,Coherence.blend_score,fair,fair]
  ring

theorem separation (p : ℝ) : model (p • mixture) ((1-p) • mixture)≠fixed := by
  intro e
  have q := independent_rate p
  rw [e,fixed,Coherence.half_period.2.1] at q
  norm_num at q

end ClockFlow.SourceSign
