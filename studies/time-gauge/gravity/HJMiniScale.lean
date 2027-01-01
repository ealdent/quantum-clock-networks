import HJCoMoving

/-!
# Scale momentum in the ADM constraint

The coordinate is α = log a, so its tangent scales the spatial metric by two.
The conjugate scale momentum and its orthogonal complement are defined on the
full configuration space, before specializing to a homogeneous slice.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def scaleVector (z : Q) : Fields J := (2 : ℝ) • metricDilation.X z

def scaleMomentum (P : ℝ) (z : Q) : Fields J :=
  (P / (3 * volume.val z)) • momentumAt z volume

def horizontal (z : Q) (p : Fields J) : Fields J :=
  p - scaleMomentum (pairing p (scaleVector z)) z

def kinetic (z : Q) (p : Fields J) : ℝ := pairing p ((kernel 1).A z p)

def baseEnergy (Λ α P : ℝ) : ℝ :=
  -P^2 / (24 * (Real.exp α)^3) + 2 * Λ * (Real.exp α)^3

def constraint (Λ α P : ℝ) (k : ℕ) (x p : ℝ) : ℝ :=
  baseEnergy Λ α P + (((Real.exp α)^3)⁻¹ * p^2 + Real.exp α * (k : ℝ)^2 * x^2 / 4)

theorem volume_unit : volume.val background = 1 := by
  change region.calculus.value (flat 0) metric.v = 1
  rw [← smeared_one, volume_value, origin_volume, one_mul, avg_one]

theorem volume_pos (z : Q) : 0 < volume.val z := volume_positive z

theorem scale_volume (z : Q) :
    pairing (momentumAt z volume) (scaleVector z) = 3 * volume.val z := by
  have h : pairing (momentumAt z volume) (metricDilation.X z) = 3/2 * volume.val z :=
    congrFun (congrArg Subtype.val volume_weight) z
  rw [scaleVector, map_smul, smul_eq_mul, h]
  ring

theorem scale_deriv (α : ℝ) (z : Q) (a : Integrated) :
    HasDerivAt (fun β : ℝ => a.val (rescale (2*β) z))
      (pairing (momentumAt (rescale (2*α) z) a) (scaleVector (rescale (2*α) z))) α := by
  have h := (dilation_deriv a (2*α) z).comp α ((hasDerivAt_id' α).const_mul 2)
  rw [mul_one, mul_comm, scaleAt, directionAt_eval] at h
  rw [scaleVector, map_smul, smul_eq_mul]
  exact h

theorem scale_canonical (P : ℝ) (z : Q) :
    pairing (scaleMomentum P z) (scaleVector z) = P := by
  have h := (volume_pos z).ne'
  rw [scaleMomentum, map_smul, LinearMap.smul_apply, smul_eq_mul, scale_volume]
  field_simp

theorem horizontal_scale (z : Q) (p : Fields J) :
    pairing (horizontal z p) (scaleVector z) = 0 := by
  rw [horizontal, map_sub, LinearMap.sub_apply, scale_canonical, sub_self]

theorem horizontal_orthogonal (z : Q) (p : Fields J) :
    pairing (horizontal z p) ((kernel 1).A z (momentumAt z volume)) = 0 := by
  have h := horizontal_scale z p
  rw [scaleVector, map_smul, smul_eq_mul] at h
  rw [volume_push, map_smul, smul_eq_mul]
  linarith

theorem scale_kinetic (P : ℝ) (z : Q) :
    kinetic z (scaleMomentum P z) = -P^2 / (24 * volume.val z) := by
  have h := (volume_pos z).ne'
  simp only [kinetic, scaleMomentum, map_smul, LinearMap.smul_apply, smul_eq_mul, volume_energy]
  field_simp
  ring

theorem kinetic_split (P : ℝ) (z : Q) (p : Fields J)
    (hp : pairing p (scaleVector z) = 0) :
    kinetic z (scaleMomentum P z + p) = -P^2 / (24 * volume.val z) + kinetic z p := by
  have h : pairing p ((kernel 1).A z (scaleMomentum P z)) = 0 := by
    rw [scaleVector, map_smul, smul_eq_mul] at hp
    rw [scaleMomentum, map_smul, volume_push, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [show pairing p (metricDilation.X z) = 0 from by linarith, mul_zero, mul_zero]
  rw [← scale_kinetic]
  unfold kinetic
  rw [map_add, map_add, LinearMap.add_apply, map_add, map_add,
    (kernel 1).sym z (scaleMomentum P z) p, h, zero_add, add_zero]

theorem horizontal_kinetic (z : Q) (p : Fields J) :
    kinetic z (horizontal z p) =
      kinetic z p + (pairing p (scaleVector z))^2 / (24 * volume.val z) := by
  have h := kinetic_split (pairing p (scaleVector z)) z (horizontal z p) (horizontal_scale z p)
  rw [show scaleMomentum (pairing p (scaleVector z)) z + horizontal z p = p by
    rw [horizontal, add_sub_cancel], neg_div] at h
  linarith

theorem exact_split (Λ α P : ℝ) (z : Q) (p : Fields J)
    (hz : volume.val z = (Real.exp α)^3) (hp : pairing p (scaleVector z) = 0) :
    classicalADM Λ z (scaleMomentum P z + p) =
      baseEnergy Λ α P + (kinetic z p + (curvature 1).val z) := by
  rw [classicalADM_split, ← kinetic, kinetic_split P z p hp, hz, baseEnergy]
  ring

theorem homogeneous_volume (α : ℝ) :
    volume.val (rescale (2*α) background) = (Real.exp α)^3 := by
  rw [finite_weight _ _ volume_weight, volume_unit, mul_one, ← Real.exp_nat_mul]
  push_cast
  ring_nf

theorem homogeneous_energy (Λ α P : ℝ) :
    let z := rescale (2*α) background
    classicalADM Λ z (scaleMomentum P z) = baseEnergy Λ α P := by
  dsimp only
  rw [classicalADM_split, ← kinetic, scale_kinetic, homogeneous_volume,
    curvature_critical_value (scaledOrigin_critical _), add_zero]
  rfl

#print axioms volume_unit
#print axioms scale_volume
#print axioms scale_deriv
#print axioms scale_canonical
#print axioms horizontal_scale
#print axioms horizontal_orthogonal
#print axioms scale_kinetic
#print axioms kinetic_split
#print axioms horizontal_kinetic
#print axioms exact_split
#print axioms homogeneous_volume
#print axioms homogeneous_energy

end ADM.Quantum.HJ.Mini
