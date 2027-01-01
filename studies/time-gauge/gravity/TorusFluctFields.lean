import TorusFluctSection

/-! # The time-dependent energy on the full product space -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J B m : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {e : ChartState → ℝ}

open TorusAtlas.Clip (compact data_cont)
open MeasureTheory

def probeZero (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (f : ChartState → ℝ) (hf : Continuous f) : Probe AllMode where
  value z := f (weaken (phasePoint β ρ w 0 z))
  measurable := by
    letI := AntiWick.Infinite.allMode_countable
    exact (hf.comp ((data_cont β ρ w.pos (s+0)).comp
      (continuous_const.prodMk continuous_id))).measurable
  cap := Classical.choose ((compact s a).exists_bound_of_continuousOn hf.continuousOn)
  bounded z := by
    rw [← Real.norm_eq_abs]
    exact Classical.choose_spec ((compact s a).exists_bound_of_continuousOn hf.continuousOn) _
      (mem_compactSet (point_mem β ρ w (by rw [abs_zero]; exact w.pos.le) z))

def minus (A B : Probe AllMode) : Probe AllMode where
  value z := A.value z - B.value z
  measurable := A.measurable.sub B.measurable
  cap := A.cap + B.cap
  bounded z := (abs_sub _ _).trans (add_le_add (A.bounded z) (B.bounded z))

variable (β ρ w)

def mom := probeZero β ρ w (fun y => physicalMass y.2.2)
  (physicalMass_smooth.continuous.comp continuous_snd.snd)

def start := probeZero β ρ w vacuumEnergy vacuumEnergy_smooth.continuous

def meter (t : ℝ) := minus (start β ρ w) (times (inertia s - inertia (s+t)) (mom β ρ w))

theorem meter_value (t : ℝ) (z : Labels) :
    (meter β ρ w t).value z = energy β ρ w t z := by
  change vacuumEnergy (weaken (phasePoint β ρ w 0 z)) -
    (inertia s - inertia (s+t)) * physicalMass (weaken (phasePoint β ρ w 0 z)).2.2 =
      vacuumEnergy (weaken (phasePoint β ρ w t z))
  rw [vacuumEnergy_eval,vacuumEnergy_eval]
  simp only [phasePoint,data,add_zero]
  change _ - _ * physicalMass (TorusAtlas.weakCoord (TorusAtlas.Clip.bound w.pos (rawP β ρ β.unit z))) = _
  ring

theorem meter_op (t : ℝ) :
    (meter β ρ w t).op = (start β ρ w).op -
      (inertia s - inertia (s+t)) • (mom β ρ w).op := by
  unfold meter
  rw [sub_op (A:=start β ρ w) (B:=times (inertia s - inertia (s+t)) (mom β ρ w))
    (fun _ => rfl),times_op,Complex.coe_smul]

theorem meter_momentum (t : ℝ) (z : Labels) :
    inertia (s+t) * (mom β ρ w).value z ≤ (meter β ρ w t).value z := by
  rw [meter_value,energy,vacuumEnergy_eval]
  exact le_add_of_nonneg_left (add_nonneg (physicalMass_pos _) (stiffness_pos _))

#print axioms meter_value
#print axioms meter_op
#print axioms meter_momentum

end ADM.Quantum.Osgood.Noise
