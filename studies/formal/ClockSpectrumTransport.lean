import Formal.ClockReservoirPhysical

/-!
Use the actual controlled unitaries on legal words. On the three
forbidden words complete the transport with the identity. This is
an invertible change of basis on the whole device.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Universal Selection

variable (A B : Family (ZMod d) X) (p : Choice d) (l : Flags)
def track : Operator (Device d X) := if valid l then carry A B p l else 1

theorem preserves : Exact (track A B p l) := by
  unfold track
  split
  next h => exact dot_of_isometry _ (carry_norm A B p l h)
  exact fun _ _ => rfl

theorem onto : Function.Surjective (track A B p l) := by
  apply LinearMap.injective_iff_surjective.mp
  intro u v e
  have h : dot (u-v) (u-v) = 0 := by
    rw [← preserves A B p l,map_sub,e,sub_self]
    simp [dot]
  rw [dot_self,Complex.ofReal_eq_zero,weight_zero] at h
  exact sub_eq_zero.mp h

theorem idle (i : Bool) (x y : ZMod d) (h : Offset.ready i l) :
    track A B (arrange i x y) l = track A B (arrange i 0 y) l := by
  rcases l with ⟨_|_,_|_,_|_⟩ <;> cases i <;>
    simp [Offset.ready,arrange,track,valid,carry] at *

variable (w : Device d X → ℂ)
theorem transitions :
    first A p.1 (track A B p start w) = track A B p onlyA w ∧
    second B p.2 (track A B p start w) = track A B p onlyB w ∧
    first A p.1 (track A B p onlyB w) = track A B p both w ∧
    second B p.2 (track A B p onlyA w) = track A B p both w ∧
    Offset.write (offsets A B) (track A B p both w) = track A B p stored w := by
  simp [track,Offset.start,onlyA,onlyB,both,stored,valid,carry,Module.End.mul_apply]
  exact DFunLike.congr_fun (Offset.disjoint A B p).eq w

end ClockNetwork.Spectrum
