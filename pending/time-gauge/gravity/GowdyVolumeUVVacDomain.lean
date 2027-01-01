import GowdyVolumeUVVacCriterion
import GowdyVolumeUVSecant
import GowdyVolumeUVPacketLimit

/-! # The vacuum belongs to the closed domain exactly at finite second moment -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


theorem vacuum_fibre_energy (s A : ℝ) (hk : k ≠ 0) :
    (Ω,Complex.I • ((k:ℂ) • vacuumSpeed s A)) ∈ rowGraph s k A := by
  have hf (n : ℕ) : ∃ z, (reference ground).val n = ray z := ⟨vacLabel,ray_vacLabel.symm⟩
  obtain ⟨v,hv,hd⟩ := wave_velocity s A A hk hf
  have he := row_wave s A A hk hf hv
  rw [wave_self, hd.unique (vacuum_wave_deriv s A hk)] at he
  exact he

theorem vacuum_image (s A : ℝ) {p : Weyl.H} {z : State}
    (hg : (tensor p Ω,z) ∈ instantaneous s A) :
    ∀ᵐ k : ℝ, z k = Complex.I • (((k:ℂ) * p k) • vacuumSpeed s A) := by
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [instantaneous_mem.mp hg,tensor_ae p Ω,hne] with k hz he hk
  rw [he] at hz
  have h := (rowGraph s k A).sub_mem hz
    ((rowGraph s k A).smul_mem (p k) (vacuum_fibre_energy s A hk))
  change (p k • Ω - p k • Ω, z k - p k • Complex.I • (k:ℂ) • vacuumSpeed s A) ∈
    rowGraph s k A at h
  rw [sub_self,smul_comm (p k) Complex.I,smul_smul (p k),mul_comm (p k)] at h
  exact sub_eq_zero.mp (VolumeUVGraph.symmetric_zero _
    (rowGraph_dense s A hk) (rowGraph_symmetric s A hk) _ h)

theorem vacuum_domain_iff (s A : ℝ) (p : Weyl.H) :
    tensor p Ω ∈ (rowHamiltonian s A).domain ↔ Second p := by
  rw [LinearPMap.mem_domain_iff,rowHamiltonian_graph]
  constructor
  · rintro ⟨z,hz⟩
    refine (Lp.memLp z).of_le_mul (c := ‖vacuumSpeed s A‖⁻¹)
      (Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable p)) ?_
    filter_upwards [vacuum_image s A hz] with k hk
    rw [hk,norm_smul,Complex.norm_I,one_mul,norm_smul,mul_comm _ ‖vacuumSpeed s A‖,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (vacuumSpeed_ne s A))]
  · intro hp
    exact ⟨_,differentiable_row_at ((vacuum_packet_iff s A p).mpr hp)⟩

theorem vacuum_deriv_tensor (s A : ℝ) {p : Weyl.H} (hp : Second p) :
    HasDerivAt (orbit s A (tensor p Ω))
      (tensor (hp.toLp _) (vacuumSpeed s A)) A := by
  apply ((vacuum_packet_iff s A p).mpr hp).hasDerivAt.congr_deriv
  apply Lp.ext
  filter_upwards [vacuum_packet_deriv s A hp,tensor_ae (hp.toLp _) (vacuumSpeed s A),
    hp.coeFn_toLp] with k he ht hk
  rw [he,ht,hk]

theorem vacuum_deriv_sq (s A : ℝ) {p : Weyl.H} (hp : Second p) :
    ‖deriv (orbit s A (tensor p Ω)) A‖^2 =
      (∫ k : ℝ, ‖(k:ℂ) * p k‖^2) * (s^2 + ‖tangent A‖^2) := by
  rw [(vacuum_deriv_tensor s A hp).deriv,tensor_norm,mul_pow,vacuumSpeed_sq,
    ← ArealEnergy.integral_norm_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp] with k hk
  rw [hk]

#print axioms vacuum_fibre_energy
#print axioms vacuum_image
#print axioms vacuum_domain_iff
#print axioms vacuum_deriv_tensor
#print axioms vacuum_deriv_sq

end ADM.Gowdy.VolumeUV
