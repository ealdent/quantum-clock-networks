import TorusOrbitEnergy

/-! # Isolating a homogeneous metric shear for the semiclassical clock -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Ball Coord shearUnit weaken weakCoord)
open TorusAtlas.Clip (Slots slots Window domain domain_iff data rawQ rawP single)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m B C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ : ChartState} {j : Fin 5} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

def erase (j : Fin 5) (z : Labels) : Labels := Function.update z (.inl j) 0

def phasePoint (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (t : ℝ)
    (z : Labels) := data β ρ w.pos β.unit (s+t) z

def energy (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (t : ℝ) (z : Labels) := vacuumEnergy (weaken (phasePoint β ρ w t z))

def spectator (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (j : Fin 5)
    (t : ℝ) (z : Labels) := energy β ρ w t (erase j z)

theorem spectator_nonnegative (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (t : ℝ) (z : Labels) : 0 ≤ spectator β ρ w j t z := vacuumEnergy_pos _

theorem erase_update (j : Fin 5) (z : Labels) (y : ℂ) :
    erase j (Function.update z (.inl j) y) = erase j z := by
  simp [erase]

theorem spectator_update (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (j : Fin 5) (t : ℝ) (z : Labels) (y : ℂ) :
    spectator β ρ w j t (Function.update z (.inl j) y) = spectator β ρ w j t z := by
  rw [spectator,erase_update]
  rfl

theorem point_mem (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ht : |t| ≤ a) (z : Labels) : phasePoint β ρ w t z ∈ domain s a :=
  TorusAtlas.Clip.data_mem β ρ w.pos (by simpa only [add_sub_cancel_left] using ht) _ _

theorem clock_value (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (ht : |t| ≤ a) (z : Labels) :
    (clockK β ρ w t).value z = (-4/c) * u.H (phasePoint β ρ w t z) := by
  change (-4/c) * u.H (data β ρ w.pos β.unit (TorusAtlas.Clip.time s a (s+t)) z) = _
  rw [TorusAtlas.Clip.time_eq (show |s+t-s| ≤ a by simpa only [add_sub_cancel_left] using ht)]
  rfl

#print axioms spectator_nonnegative
#print axioms erase_update
#print axioms spectator_update
#print axioms point_mem
#print axioms clock_value

end ADM.Quantum.Osgood.Noise
