import ClockFlow.InterferenceSigns

/-! Equal one-copy statistics permit a common hidden sign or independent signs. Only the former preserves the gap. -/
noncomputable section
namespace ClockFlow.Interference
open Matrix Finset Conserving
open Order (archive)
open Tag (ket state weight complete)
open Partition (Sharp)
open Commands (total records)
open Repeat (bit)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
  {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {C E : L → Operator J}
  {P Q : Operator L}

open Answer (dot)
open Coherence (blend blend_score)
open Shifts

def turn (s : Bool) : Operator Answers := if s then 1 else -1

def candidate (s : Bool) :=
  book (encode (turn s) (reading true)) (encode 1 (reading false)) mixture

theorem turn_ok (s : Bool) : turn s ∈ unitary (Operator Answers) := by
  cases s
  · exact negative _
  exact (unitary _).one_mem

theorem candidate_ok (s : Bool) : GroundRelation.density (candidate s) :=
  book_ok (complete_encode (turn_ok s) (reading_ok _).complete)
    (complete_encode (unitary _).one_mem (reading_ok _).complete) mix_density

theorem candidate_rate (s : Bool) :
    rate target + 1/64 ≤ rate (candidate s) :=
  floor_clock (turn_ok s) (unitary _).one_mem (reading_ok _) (reading_ok _) mix_density

theorem average : target=blend (1/2) (candidate true) (candidate false) := by
  unfold candidate
  rw [show turn true=1 from rfl,show turn false= -1 from rfl,
    as_is,as_is,reverse]
  exact random mix_density.1.isHermitian (matched true) (matched false) mixed

theorem linear (F : Operator (Bool × Answers)) (m : ℝ) (u : ∀ s, dot (candidate s) F≤m) :
    dot target F≤m := by
  rw [average,blend_score]
  linarith [u true,u false]

def sharedCoin := Paired.correlated (candidate true) (candidate false)

theorem shared_ok : GroundRelation.density sharedCoin :=
  Paired.correlation_ok (candidate_ok true) (candidate_ok false)

theorem same_local (F : Operator (Bool × Answers)) :
    dot sharedCoin (F ⊗ₖ (1:Operator (Bool × Answers)))=dot target F ∧
    dot sharedCoin ((1:Operator (Bool × Answers)) ⊗ₖ F)=dot target F := by
  rw [average]
  exact Paired.local_mixture (candidate_ok true) (candidate_ok false) F

theorem distinguishes : rate target + 1/64 ≤ dot sharedCoin (swapTest Answers) := by
  rw [sharedCoin,Paired.correlated,blend_score]
  have t := candidate_rate true
  have f := candidate_rate false
  unfold rate at t f ⊢
  linarith

end ClockFlow.Interference
