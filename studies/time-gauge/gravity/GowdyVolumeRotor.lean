import GowdyVolumeRotorClassification
import GowdyVolumeRotorTransition
import GowdyVolumeRotorUpper

/-! # A cyclic two-field lattice with a quantized signed scale

For the normalized constant wave in the physical fixed space, the
interaction gives a nonzero transition to an orthogonal unit vector.
The same transverse norm determines the initial distance to the set
of all products after superposing signed scales. Its finite-size
bounds are in ready_sharp. The time limits are at each fixed lattice
and impose no uniform neighborhood in the mesh parameters.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier VolumeProp VolumeGraph
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {N m : ℕ} [NeZero N] [NeZero m] {η : ℝ} (δ hbar a : ℝ)
local notation "D" => regulator N m δ η hbar
local notation "v" => ready N m δ η hbar

theorem ready_transition (hN : 2 ≤ N) (hm : 3 ≤ m) (hη : 0 < η) :
    Transition D a v :=
  transition D a (ready_ne N m δ η hbar) (ready_P N m δ η hbar a)
    (ready_C hN hm hη a)

theorem ready_spread_pos (hN : 2 ≤ N) (hm : 3 ≤ m) (hη : 0 < η) :
    0 < spread D a v :=
  norm_pos_iff.mpr (reject_ne (ready_C hN hm hη a))

theorem ready_gap (hN : 2 ≤ N) (hm : 3 ≤ m) (hη : 0 < η) {f : Weyl.H} (hf : f ≠ 0) :
    Gap D a f v :=
  entanglement_gap D a hf (ready_ne N m δ η hbar) (ready_C hN hm hη a)

theorem ready_phased_rate (hN : 2 ≤ N) (hm : 3 ≤ m) (hη : 0 < η) {f : Weyl.H} (hf : f ≠ 0)
    {X : ℝ → Kin (fixed (lattice N m δ η hbar))} (h : Phased D a f v X) :
    Rate f a (spread D a v) X :=
  rate D a hf (ready_ne N m δ η hbar) (ready_C hN hm hη a) h

theorem ready_rate (hN : 2 ≤ N) (hm : 3 ≤ m) (hη : 0 < η) {f : Weyl.H} (hf : f ≠ 0) :
    Rate f a (spread D a v) (fun t => (dynamics D).U a t (tensor f v)) :=
  ready_phased_rate δ hbar a hN hm hη hf (unphased D a f v)


#print axioms ready_transition
#print axioms ready_spread_pos
#print axioms ready_gap
#print axioms ready_phased_rate
#print axioms ready_rate
end ADM.Gowdy.VolumeRotor
