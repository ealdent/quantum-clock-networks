import TorusOrbitEnergyBand

/-! # The exact differential and scale derivative of the positive energy -/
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

theorem inertia_deriv (r : ℝ) : HasDerivAt inertia (-4 * inertia r) r := by
  have h := (((hasDerivAt_id' r).const_mul (-4)).exp).const_mul 4
  convert h using 1
  unfold inertia
  ring

private theorem through {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (hf : ContDiff ℝ 2 f) (x v : X) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) (fderiv ℝ f x v) 0 := by
  have hp : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  exact ((hf.contDiffAt (x:=x)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)

theorem vacuumEnergy_differential (y v : ChartState) :
    fderiv ℝ vacuumEnergy y v =
      fderiv ℝ physicalMass y.2.1 v.2.1 + fderiv ℝ stiffness y.2.1 v.2.1 +
      ((-4*inertia y.1*v.1)*physicalMass y.2.2 +
        inertia y.1*fderiv ℝ physicalMass y.2.2 v.2.2) := by
  have hi : HasDerivAt (fun t : ℝ => inertia (y.1+t • v.1))
      (-4 * inertia y.1 * v.1) 0 := by
    have hr : HasDerivAt (fun t : ℝ => y.1+t • v.1) v.1 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v.1).const_add y.1
    exact (inertia_deriv y.1).comp_of_eq 0 hr (by simp)
  have h := ((through physicalMass_smooth y.2.1 v.2.1).add
    (through stiffness_smooth y.2.1 v.2.1)).add
    (hi.mul (through physicalMass_smooth y.2.2 v.2.2))
  simp only [zero_smul,add_zero] at h
  exact (through vacuumEnergy_smooth y v).unique h

def vacuumJet (d : ChartState) := energyJet vacuumEnergy (weaken d)

theorem vacuum_position (d : ChartState) (b : Band) (k : Fin 2) :
    vacuumJet d (0,basisBand b k,0) =
      2*(1+lapWeight b)*bandRead d.2.1 b k := by
  rw [vacuumJet,energyJet,ContinuousLinearMap.comp_apply,vacuumEnergy_differential]
  change fderiv ℝ physicalMass (weakCoord d.2.1) (weakCoord (basisBand b k)) +
    fderiv ℝ stiffness (weakCoord d.2.1) (weakCoord (basisBand b k)) +
    ((-4*inertia d.1*0)*physicalMass (weakCoord d.2.2) +
        inertia d.1*fderiv ℝ physicalMass (weakCoord d.2.2) (weakCoord 0)) = _
  rw [mass_band,stiff_band,map_zero,map_zero]
  ring

theorem vacuum_momentum (d : ChartState) (b : Band) (k : Fin 2) :
    vacuumJet d (0,0,basisBand b k) = 2*inertia d.1*bandRead d.2.2 b k := by
  rw [vacuumJet,energyJet,ContinuousLinearMap.comp_apply,vacuumEnergy_differential]
  change fderiv ℝ physicalMass (weakCoord d.2.1) (weakCoord 0) +
    fderiv ℝ stiffness (weakCoord d.2.1) (weakCoord 0) +
    ((-4*inertia d.1*0)*physicalMass (weakCoord d.2.2) +
        inertia d.1*fderiv ℝ physicalMass (weakCoord d.2.2)
          (weakCoord (basisBand b k))) = _
  rw [mass_band,map_zero,map_zero,map_zero]
  ring

theorem vacuum_partial (d : ChartState) : partialTime vacuumEnergy (weaken d) =
    -4 * inertia d.1 * physicalMass (weakCoord d.2.2) := by
  rw [partialTime,unitTime,vacuumEnergy_differential]
  simp only [map_zero,mul_one,mul_zero,zero_add,add_zero]
  rfl

theorem vacuum_partial_bound (d : ChartState) :
    |partialTime vacuumEnergy (weaken d)| ≤ 4 * vacuumEnergy (weaken d) := by
  rw [vacuum_partial,vacuumEnergy_eval,abs_of_nonpos (by
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (inertia_pos _).le) (physicalMass_pos _))]
  linarith only [physicalMass_pos d.2.1,stiffness_pos d.2.1]

#print axioms vacuum_position
#print axioms vacuum_momentum
#print axioms vacuum_partial_bound
end ADM.Quantum.Osgood
