import Formal.ClockStationaryIntertwine

/-!
Coherently attach one orthogonal marker value to every occupied
energy band. The encoded input is generally entangled. Discarding the
marker implements pinching in the recorded energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {K F M : Operator X} {E : I → ℝ} (B : Bands K E)

open Selection Witness

def mark : Offset.Map X (X × I) where
  toFun u p := B.part p.2 u p.1
  map_add' _ _ := funext fun _ => by simp
  map_smul' _ _ := funext fun _ => by simp

theorem entry (u : X → ℂ) (x : X) (i : I) : mark B u (x,i) = B.part i u x := rfl

theorem isometry (u : X → ℂ) : weight (mark B u) = weight u := by
  rw [weight,Fintype.sum_prod_type,sum_comm]
  exact Grouped.mass B u

theorem discard (M : Operator X) (u : X → ℂ) :
    mean (joined M 0) (mark B u) = mean (pinch B M) u := by
  have a : joined M (0 : Operator I) =
      byLabel (Equiv.prodComm I X) (fun _ => M) := by
    apply LinearMap.ext
    intro v
    funext p
    simp [joined,byLabel]
    rfl
  rw [a,split_mean,pinched]
  rfl

theorem recorded (u : X → ℂ) (i : I) :
    condition (Meter.ket i) (mark B u) = B.part i u := by
  funext x
  simp [condition,dot,Meter.ket,entry]

end ClockNetwork.Stationary
