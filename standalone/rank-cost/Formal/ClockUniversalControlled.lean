import Formal.ClockUniversalDirect

/-!
Condition an arbitrary invariant reference effect on the two
input labels. This realizes all permitted diagonal blocks,
even under simultaneous sharp interventions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Witness Apparatus
variable (L : Model d X Y) (Q : Choice d → Operator Y)
def controlled (X : Type) : Operator (Space d X × Y) :=
  byLabel (Equiv.refl _) (fun t : Space d X => Q t.1)

theorem control_effect (e : ∀ p, Effect (Q p)) : Effect (controlled Q X) :=
  byLabel_effect _ _ (fun t => e t.1)

theorem control_sum :
    controlled Q X = ∑ p : Choice d,
      (joined (readDial p _) (0:Operator Y)) * (hold _ _ (Q p)) := by
  apply LinearMap.ext
  intro u
  funext t
  rw [LinearMap.sum_apply,sum_apply,sum_eq_single t.1.1]
  · rw [Module.End.mul_apply,left_op]
    change Q t.1.1 _ _ = if t.1.1=t.1.1 then hold _ _ (Q t.1.1) u t else 0
    rw [if_pos rfl,held]
    rfl
  · intro p _ h
    rw [Module.End.mul_apply,left_op]
    simp [readDial,Ne.symm h]
  simp

theorem control_allowed (c : ∀ p, Commute L.ref (Q p)) (x y : ZMod d) :
    Commute (jointLaw L (Meter.ket x) (Meter.ket y)) (controlled Q X) := by
  rw [control_sum]
  apply Commute.sum_right
  intro p _
  exact (dial_commutes p L x y).mul_right (lift_commute _ _ _ _ (Commute.zero_right _) (c p))

theorem sharp_control (c : ∀ p, Commute L.ref (Q p)) : Sharp L (controlled Q X) := by
  intro i x
  cases i
  · exact control_allowed L Q c 0 x
  exact control_allowed L Q c x 0

end ClockNetwork.Universal
