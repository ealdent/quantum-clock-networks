import WeightLabelsOps

/-! # The exact two weights of the ADM scalar potential

The decomposition here holds in the algebra of local labels before integration.
The scalar self-interaction is arbitrary within the Interaction interface.
-/
noncomputable section
namespace ADM.Quantum.Weight
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 185000
set_option maxHeartbeats 850000

theorem volume_eigen (N : R) : Eigen (smearedVolume N) (3/2) := by
  unfold Eigen
  rw [scaleAt_label]
  apply Subtype.ext
  funext z
  exact dilation_rate z N

theorem odd_volume (N : R) : Odd (smearedVolume N) := by
  refine ⟨1,?_⟩
  convert volume_eigen N using 1
  norm_num

/-- At each configuration the scalar factor is constant along metric
dilation. Use the volume identity with this factor frozen in the lapse. -/
theorem matter_eigen (u : Interaction) (N : R) :
    Eigen (smearedVolume N * u.val) (3/2) := by
  unfold Eigen
  rw [scaleAt_label]
  apply Subtype.ext
  funext z
  change region.calculus.value z (metricDilation.S (smearedVolume N * u.val)) =
    (3/2:ℝ) * region.calculus.value z (smearedVolume N * u.val)
  have h := dilation_rate z (N * region.read z u.val)
  rw [metricDilation.value, volume_value] at h
  rw [metricDilation.value]
  change pairing (region.mom z (smearedVolume (N * region.read z u.val)))
    (metricDilation.X z) = _ at h
  change pairing (region.mom z (smearedVolume N * u.val)) (metricDilation.X z) =
    (3/2:ℝ) * avg (region.read z (smearedVolume N * u.val))
  rw [← region.euler] at h ⊢
  simp only [smearedVolume, Region.velocity_mul, Region.velocity_const, Region.read_const,
    map_mul, u.field, dilation_scalar, read_v, zero_mul, mul_zero, zero_add, add_zero] at h ⊢
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

theorem odd_matter (u : Interaction) (N : R) : Odd (smearedVolume N * u.val) := by
  refine ⟨1,?_⟩
  convert matter_eigen u N using 1
  norm_num

theorem potential_eq (u : Interaction) (Λ : ℝ) (N : R) :
    (normal u Λ N).U = (normal (Interaction.const 0) 0 N).U +
      smearedVolume N * (u.plus (Interaction.const (2*Λ))).val := by
  simp only [normal, Region.normal_U, potentialDensity, smearedVolume, Interaction.localState,
    Interaction.const, Interaction.plus, State.rest, Metric.energy, Metric.kinetic,
    Metric.tau, Metric.normGrad, minimal, constR, map_mul, map_zero, map_ofNat]
  ring

theorem split_potential (u : Interaction) (Λ : ℝ) (N : R) :
    ∃ a b : L, Odd a ∧ Odd b ∧ (normal u Λ N).U = a + b := by
  refine ⟨_,_,⟨0,?_⟩,odd_matter _ _,potential_eq u Λ N⟩
  rw [Int.cast_zero, zero_add]
  exact scale_curvature N

#print axioms volume_eigen
#print axioms odd_volume
#print axioms matter_eigen
#print axioms odd_matter
#print axioms potential_eq
#print axioms split_potential
end ADM.Quantum.Weight
