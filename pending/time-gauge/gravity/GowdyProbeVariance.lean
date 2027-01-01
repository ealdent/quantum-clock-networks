import GowdyProbeGraph

/-! # Exact fluctuations of the radial probe relative to the control -/
noncomputable section
namespace ADM.Gowdy.Operator.Probe
open MeasureTheory Weyl Physical Renorm Product Filter UV Spectrum
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


variable (A : Prescription) (i : ℕ)

theorem vac_inner : ⟪vacuumKet,vacuumKet⟫_ℂ = 1 := gen_rest ▸ gen_inner rest

theorem diagonal_entry :
    ⟪excitation i,result A i⟫_ℂ =
    ⟪vacuumKet,A.act rest⟫_ℂ + 4 * ((A.F i).mean:ℂ) := by
  have h := (flipAt i).inner_map_map vacuumKet (other A i)
  rw [flip_vac] at h
  rw [result,inner_add_right,h,local_inner,response,inner_add_right,inner_smul_right,
    side_radial,radial_norm,other,inner_sub_right,Prescription.term,rest_action,
    inner_add_right,inner_smul_right,inner_smul_right,vac_inner,vacuum_orthogonal]
  push_cast
  ring

def center := other A i - ⟪vacuumKet,other A i⟫_ℂ • vacuumKet

theorem center_orthogonal (u : H₂) :
    ⟪localKet i u,center A i⟫_ℂ = 0 := by
  have h : reflectAt i (center A i) = center A i := by
    have r : reflectAt i vacuumKet = vacuumKet := reflect_empty _ _ rfl
    rw [center,map_sub,map_smul,other_even,r]
  have h' := slot_project rest i rfl u h
  rw [pack_rest,gen_rest] at h'
  rw [localKet,h',center,inner_sub_right,inner_smul_right,vac_inner,mul_one,sub_self,mul_zero]

theorem center_flipped (u : H₂) :
    ⟪localKet i u,flipAt i (center A i)⟫_ℂ = 0 := by
  have e := (flipAt i).inner_map_map (localKet i (swapPair u)) (center A i)
  have h : swapPair (swapPair u) = u := Submodule.reflection_reflection _ _
  rw [center_orthogonal,flipAt,localKet,site_slot,h] at e
  exact e

theorem centered_vacuum :
    A.act rest - ⟪vacuumKet,A.act rest⟫_ℂ • vacuumKet =
    (2 * (A.F i).pair) • excitation i + center A i := by
  rw [center,other,inner_sub_right,Prescription.term,rest_action,
    inner_add_right,inner_smul_right,inner_smul_right,vac_inner,vacuum_orthogonal]
  module

theorem centered_probe :
    result A i - ⟪excitation i,result A i⟫_ℂ • excitation i =
      localKet i (side (A.F i)) + flipAt i (center A i) := by
  rw [diagonal_entry,result,center,map_sub,map_smul,flip_vac,response,
    map_add,map_smul,local_radial,other,inner_sub_right,Prescription.term,rest_action,
    inner_add_right,inner_smul_right,inner_smul_right,vac_inner,vacuum_orthogonal]
  push_cast
  module

theorem excess_variance :
    ‖result A i - ⟪excitation i,result A i⟫_ℂ • excitation i‖^2 =
    ‖A.act rest - ⟪vacuumKet,A.act rest⟫_ℂ • vacuumKet‖^2 + 16 * ‖(A.F i).pair‖^2 := by
  have h := center_orthogonal A i radial
  rw [local_radial] at h
  rw [centered_probe,centered_vacuum,
    orthogonal_add _ _ (center_flipped A i _),local_norm,side_norm,
    LinearIsometryEquiv.norm_map,
    orthogonal_add _ _ (by rw [inner_smul_left,h,mul_zero]),
    norm_smul,excitation_orthonormal.1 i,norm_mul,Complex.norm_ofNat]
  ring

theorem output_mean :
    ⟪physicalPair i,output A i⟫_ℂ = period⁻¹ *
      (⟪Physical.vacuum,A.onVacuum⟫_ℂ + 4 * ((A.F i).mean:ℂ)) := by
  rw [output,inner_smul_right]
  exact congrArg (period⁻¹ * ·) (diagonal_entry A i)

theorem output_variance :
    ‖output A i - ⟪physicalPair i,output A i⟫_ℂ • physicalPair i‖^2 =
    (‖A.onVacuum - ⟪Physical.vacuum,A.onVacuum⟫_ℂ • Physical.vacuum‖^2 +
      16 * ‖(A.F i).pair‖^2) / Back.period^2 := by
  rw [output,inner_smul_right,mul_smul,←smul_sub,norm_smul,mul_pow,norm_inv,period_norm]
  change Back.period⁻¹^2 * ‖result A i - ⟪excitation i,result A i⟫_ℂ • excitation i‖^2 =
    (‖A.act rest - ⟪vacuumKet,A.act rest⟫_ℂ • vacuumKet‖^2 + _) / _
  rw [excess_variance]
  ring

#print axioms diagonal_entry
#print axioms excess_variance
#print axioms output_mean
#print axioms output_variance
end ADM.Gowdy.Operator.Probe
