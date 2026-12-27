import Formal.ClockReservoirCalibration

/-!
One single normalized joint measurement implements
all the calibrated effects. The joint operators commute
exactly with the fixed total Hamiltonian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Witness
variable {H : Operator X} (B : Basis H I)
variable (r : Reference Y) (T : Shift B.energy r Z)
variable (s : SymmetricOp H)
variable {m : ℕ} [NeZero m] (Q : ZMod m → Operator X) (p : POVM Q)
def implements (G : Operator X) (ref : Reference Y) (M : ZMod m → Operator X) :=
  ∃ F : ZMod m → Operator (X × Y), POVM F ∧
    (∀ k, Commute (joined G ref.law) (F k)) ∧
    ∀ k u, mean (F k) (product u ref.state) = mean (M k) u

theorem realizes (w : implements H r Q) (k : ZMod m) : r.realizes H (Q k) := by
  obtain ⟨F,h,c,g⟩ := w
  exact ⟨F k,h.1 k,c k,g k⟩

include p in
theorem prepare : POVM (fun k => device B r T m (Q k)) := by
  have a := induced Q (synth B) (norm_synth B) p
  exact joint_measurement B r T _ (corrected_measurement _ T.high _ a)

include p s in
theorem measurement :
    implements H r (fun k => mixed m T.visibility (Q k)) := by
  exact ⟨_,prepare B r T Q p,fun _ => reading_invariant B r T _ s,
    fun _ => calibrated B r T m _⟩

end ClockNetwork.Reservoir
