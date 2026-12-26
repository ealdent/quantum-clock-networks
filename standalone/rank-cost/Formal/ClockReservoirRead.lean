import Formal.ClockReservoirIsometry

/-!
After the transfer, an arbitrary effect on the old
energy label commutes with the remaining energy. Pull
it back to the physical system and its finite reference.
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
variable (A : Operator I)
def reading := pullback (deposit B r T) (joined A 0)

omit [DecidableEq I] in
theorem free_effect (g : Effect A) : Effect (joined A (0:Operator Z)) := by
  have w : joined A (0:Operator Z) =
      byLabel (Equiv.prodComm Z I) (fun _ => A) := by
    apply LinearMap.ext
    intro u
    funext t
    rw [left_op]
    rfl
  rw [w]
  exact byLabel_effect _ _ fun _ => g

theorem reading_effect (g : Effect A) : Effect (reading B r T A) :=
  pulled_effect _ _ (deposit_iso B r T) (free_effect A g)

theorem reading_invariant (s : SymmetricOp H) :
    Commute (joined H r.law) (reading B r T A) :=
  pulled_commutes _ _ _ (hold I Z T.out) (joined_sym _ _ s r.herm)
    (hold_sym _ T.herm) (transfers B r T)
    (lift_commute _ _ _ _ (Commute.zero_left _) (Commute.zero_right _))

theorem readout (u v : X × Y → ℂ) :
    dot u (reading B r T A v) =
    ∑ z, dot (fun i => deposit B r T u (i,z)) (A (fun i => deposit B r T v (i,z))) := by
  rw [reading,pull_form,dot,Fintype.sum_prod_type,sum_comm]
  simp only [dot,left_op]

end ClockNetwork.Reservoir
