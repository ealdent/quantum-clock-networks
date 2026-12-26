import Formal.ClockGroupedReference

/-!
For each normalized source pair the same reference works with the
whole clock. The joint effects may depend on the two preparations.
The target is any measurement of the last flag and pointer.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Reservoir Flag
variable (a : ℝ) (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G) (f : weight φ = 1) (l : weight ψ = 1)
include s f l

theorem local_rule (n : ℕ) [NeZero n] {m : ℕ} [NeZero m] (Q : Meter m (Window d)) :
    Reservoir.common a φ ψ P (reference n a) (diluted n Q) := by
  unfold Reservoir.common
  simp only [diluted_lift]
  have h := Offset.conserves P s d
  exact fixed_law n a (Offset.law (left P d) (right P d) φ ψ)
    (liftDevice (deviceEnergy G d)) (Offset.symmetric _ _ φ ψ)
    (Spectrum.label _ _ φ ψ f l) (lift_sym _ h.herm)
    (Offset.commutes _ _ _ h φ ψ).symm _ (local_povm Q)
    (fun k => (Flag.free _ (Register.independentOp (copies G (Slots d)))).symm)

theorem all_meters (n : ℕ) [NeZero n] {m : ℕ} [NeZero m] (Q : Meter m (Window d)) :
    Apparatus.permitted (reference n a) a φ ψ P (diluted n Q) :=
  compatible _ _ _ _ _ _ (local_rule a φ ψ P s f l n Q)

end ClockNetwork.Grouped
