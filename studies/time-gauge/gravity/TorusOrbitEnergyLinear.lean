import TorusOrbitEnergyRegular

/-! # Harmonic oscillator plus the position correction -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a}
  {d y z : ChartState} {x p : Slots} {L M : Differential} {i : Site} {b : Band}

/-- The flat physical L² size of the two independent components. -/
def sizeTT (d : ChartState) := Real.sqrt (comovingSq d)

theorem sizeTT_nonneg (d : ChartState) : 0 ≤ sizeTT d := Real.sqrt_nonneg _

theorem sizeTT_sq (d : ChartState) : sizeTT d ^ 2 = comovingSq d :=
  Real.sq_sqrt (comovingSq_pos d)

theorem bandRead_size (d : ChartState) (b : Band) (k : Fin 2) :
    |bandRead d.2.1 b k| ≤ sizeTT d ∧ |bandRead d.2.2 b k| ≤ sizeTT d := by
  have p := sizeTT_nonneg d
  constructor
  · apply le_of_sq_le_sq _ p
    rw [sq_abs,sizeTT_sq]
    exact (band_mass d.2.1 b k).trans (le_add_of_nonneg_right (physicalMass_pos d.2.2))
  apply le_of_sq_le_sq _ p
  rw [sq_abs,sizeTT_sq]
  exact (band_mass d.2.2 b k).trans (le_add_of_nonneg_left (physicalMass_pos d.2.1))

def massJet (d : ChartState) : Differential :=
  (fderiv ℝ physicalMass (weakCoord d.2.1)).comp (weakCoord.comp
    ((ContinuousLinearMap.fst ℝ Coord Coord).comp
     (ContinuousLinearMap.snd ℝ ℝ (Coord × Coord))))

theorem massJet_position (d : ChartState) (b : Band) (k : Fin 2) :
    massJet d (0,basisBand b k,0) = 2 * bandRead d.2.1 b k := mass_band _ _ _

theorem massJet_momentum (d : ChartState) (v : Coord) : massJet d (0,0,v) = 0 := by
  change fderiv ℝ physicalMass _ (weakCoord 0) = _
  rw [map_zero,map_zero]

def inverseClock (c r : ℝ) := -c / exp r
def oscillatorJet (c : ℝ) (d : ChartState) :=
  (-exp d.1 / c) • (vacuumJet d - massJet d)

theorem oscillator_split (hc : c ≠ 0) (d : ChartState) :
    vacuumJet d - inverseClock c d.1 • oscillatorJet c d = massJet d := by
  unfold oscillatorJet inverseClock
  rw [smul_smul,show -c / exp d.1 * (-exp d.1 / c) = 1 by
    field_simp [(Real.exp_pos _).ne'],one_smul]
  exact sub_sub_cancel (vacuumJet d) (massJet d)

theorem oscillator_position (c : ℝ) (d : ChartState) (b : Band) (k : Fin 2) :
    oscillatorJet c d (0,basisBand b k,0) =
    (-4/c) * (exp d.1 / 2 * lapWeight b) * bandRead d.2.1 b k := by
  rw [oscillatorJet,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,smul_eq_mul,
    vacuum_position,massJet_position]
  ring

def speedFactor (c r : ℝ) := (-4/c) * (2 * exp (-3*r))

theorem oscillator_momentum (c : ℝ) (d : ChartState) (b : Band) (k : Fin 2) :
    oscillatorJet c d (0,0,basisBand b k) =
      speedFactor c d.1 * bandRead d.2.2 b k := by
  have he : exp (-3*d.1) = exp d.1 * exp (-4*d.1) := by rw [← Real.exp_add]; ring_nf
  rw [oscillatorJet,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,smul_eq_mul,
    vacuum_momentum,massJet_momentum,speedFactor,inertia,he]
  ring

theorem speedFactor_bound (c : ℝ) (hd : d ∈ domain s a) :
    |speedFactor c d.1| ≤ |speedFactor c (s-a)| := by
  obtain ⟨hm,_⟩ := abs_le.mp (domain_iff.mp hd).1
  unfold speedFactor
  simp only [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (abs_nonneg _))
    (abs_nonneg _)

/-- The remainder uses the actual Hamiltonian of unit log-scale speed. -/
def vacuumRemainder (u : Atlas s c) (d : ChartState) :=
  clockJet u d - oscillatorJet c d

def RateRemainder (u : Atlas s c) (a B : ℝ) := ∀ d ∈ domain s a, ∀ b : Band,
  magBand (vacuumRemainder u d) b ≤ B * sizeTT d / (bandFreq b)^6

#print axioms oscillator_split
#print axioms oscillator_position
#print axioms oscillator_momentum
end ADM.Quantum.Osgood
