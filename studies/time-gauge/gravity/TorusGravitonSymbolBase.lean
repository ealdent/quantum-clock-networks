import TorusGravitonBase
import TorusFluctShear

/-! # Two independent traveling entries and the energy in the remaining modes -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff ComplexConjugate
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open LatticeCharge (Site idx)
open LatticeAtlas (site envelope envelope_pos coefficient)
open TensorForm (Index K)
open TorusAtlas (Atlas Coord wave tone_apply weakCoord weaken)
open TorusAtlas.Clip (Plane Slots sqLength Window domain domain_iff data rawQ rawP sumLabel diffLabel)
open Noise (phasePoint energy point_mem clock_value)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m M C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d : ChartState} {i : Site} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def spectator (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (t : ℝ) (z : Labels) := energy β ρ w t (erase i z)

theorem spectator_nonnegative (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (t : ℝ) (z : Labels) : 0 ≤ spectator β ρ w i t z := vacuumEnergy_pos _

theorem erase_left (i : Site) (z : Labels) (x : ℂ) :
    erase i (Function.update z (left i) x) = erase i z := by
  simp only [erase,Function.update_idem]

theorem erase_right (i : Site) (z : Labels) (y : ℂ) :
    erase i (Function.update z (right i) y) = erase i z := by
  simp only [erase]
  rw [Function.update_comm (distinct i).symm,Function.update_idem]

theorem erase_update (i : Site) (z : Labels) (x y : ℂ) :
    erase i (Function.update (Function.update z (left i) x) (right i) y) = erase i z := by
  rw [erase_right,erase_left]

theorem spectator_left (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (t : ℝ) (z : Labels) (x : ℂ) :
    spectator β ρ w i t (Function.update z (left i) x) = spectator β ρ w i t z := by
  rw [spectator,erase_left]; rfl

theorem spectator_right (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (t : ℝ) (z : Labels) (y : ℂ) :
    spectator β ρ w i t (Function.update z (right i) y) = spectator β ρ w i t z := by
  rw [spectator,erase_right]; rfl

theorem spectator_update (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (i : Site) (t : ℝ) (z : Labels) (x y : ℂ) :
    spectator β ρ w i t (Function.update (Function.update z (left i) x) (right i) y) =
      spectator β ρ w i t z := by rw [spectator,erase_update]; rfl

#print axioms spectator_nonnegative
#print axioms spectator_left
#print axioms spectator_right
#print axioms spectator_update

end ADM.Quantum.Osgood.Pair
