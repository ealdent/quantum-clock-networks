import ClockFlow.SourceSignClock

/-! The decoder is made of sharp questions with a unitary sign on the answer register. It never mixes charge sectors. -/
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

theorem sign_answer (b : Bool) :
    answer b=superpose (Interference.encode (Interference.turn b) (reading true)) (reading false) := by
  cases b
  · rw [show Interference.turn false= -1 from rfl,Interference.reverse]
    simp [answer,signed,sign,reading]
  rw [show Interference.turn true=1 from rfl,Interference.as_is]
  simp [answer,signed,sign,reading]

theorem complete (b : Bool) : Tag.complete (answer b) := by
  rw [sign_answer]
  exact Coherence.normalized (Interference.complete_encode (Interference.turn_ok b)
    (Interference.reading_ok true).complete) (Interference.reading_ok false).complete

theorem preserves (b : Bool) (i : Coherence.Slots) : Commute (H ()) (answer b i) := by
  have t (s : Bool) : Commute (H ()) (Twin.decoded question s i.2) :=
    (central_iff.mp (Twin.fits_both s i.2).1 _ ⟨(),Or.inl rfl⟩).symm
  unfold answer signed superpose
  split
  · exact ((t true).smul_right _).smul_right _
  exact (t false).smul_right _

def output (b d : Bool) := archive (answer d) (seed b)

theorem valid (b d : Bool) : GroundRelation.density (output b d) :=
  archive_density (complete d) (seed_ok b)

theorem zero (b d : Bool) : system (H ())*output b d=0 :=
  Coherence.archive_kernel (preserves d) (stationary b)

theorem books (s : Bool) : Interference.reduced (archive (answer s) mixture)=
    Interference.candidate s := by
  rw [sign_answer,Interference.candidate,Interference.as_is]
  rfl

end ClockFlow.SourceSign
