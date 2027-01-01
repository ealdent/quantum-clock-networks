import GowdyVolumeUVWeighted
import GowdyVolumeUVVacLip
import GowdyVolumeUVDerivativeNorm
import GowdyVolumeUVFrozenSelf

/-! # Sharp launch criterion for momentum packets in the regular vacuum -/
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


def vacuumSpeed (s A : ℝ) : Radiation :=
  ((s:ℂ)*Complex.I) • Ω + tangent A

theorem vacuumSpeed_sq (s A : ℝ) :
    ‖vacuumSpeed s A‖^2 = s^2 + ‖tangent A‖^2 := by
  unfold vacuumSpeed
  rw [pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)]
  · simp only [norm_smul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      vacuum_unit,mul_one,← pow_two,sq_abs]
  · rw [inner_smul_left,tangent_orth,mul_zero]

theorem vacuumSpeed_ne (s A : ℝ) : vacuumSpeed s A ≠ 0 := by
  have hh : 0 < ‖tangent A‖ := norm_pos_iff.mpr (tangent_ne A)
  have hp : 0 < ‖vacuumSpeed s A‖^2 := by rw [vacuumSpeed_sq]; positivity
  intro h
  simp [h] at hp

theorem vacuum_wave_deriv (s A : ℝ) (hk : k ≠ 0) :
    HasDerivAt (fun b => wave s A Ω b k) ((k:ℂ) • vacuumSpeed s A) A := by
  refine ((affine_deriv s A k A).smul (smooth_vacuum_deriv hk A)).congr_deriv ?_
  simp only [sub_self,mul_zero,phase_zero,one_mul,smoothTower_self,
    vacuumSpeed,smul_add,smul_smul,mul_assoc,add_comm]

theorem vacuum_wave_lip (s A : ℝ) :
    ∃ D : ℝ, ∀ b : ℝ, |b-A| ≤ 1 → ∀ᵐ k : ℝ,
      ‖wave s A Ω b k - wave s A Ω A k‖ ≤ D * |k| * |b-A| := by
  obtain ⟨C,_,hc⟩ := smooth_vac_lip A
  refine ⟨C+|s|,fun b hb => ?_⟩
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with k hk
  refine (phase_wave_le ..).trans ?_
  rw [smoothTower_self,vacuum_unit,mul_one,add_mul,add_mul,mul_comm |s|]
  exact add_le_add (hc hk hb) le_rfl

def Second (p : Weyl.H) : Prop := MemLp (fun k : ℝ => (k:ℂ) * p k) 2 volume

theorem vacuum_packet_iff (s A : ℝ) (p : Weyl.H) :
    DifferentiableAt ℝ (orbit s A (tensor p Ω)) A ↔ Second p := by
  obtain ⟨D,hD⟩ := vacuum_wave_lip s A
  refine VolumeUVWeighted.weighted_iff (F := wave s A Ω) (vacuumSpeed_ne s A)
    (inFrame_tensor s A Ω p) ?_ hD
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  exact hne.mono fun _ hk => vacuum_wave_deriv s A hk

theorem vacuum_packet_deriv (s A : ℝ) {p : Weyl.H} (hp : Second p) :
    ∀ᵐ k : ℝ, deriv (orbit s A (tensor p Ω)) A k = ((k:ℂ) * p k) • vacuumSpeed s A := by
  refine VolumeUVWeighted.weighted_identify (F := wave s A Ω) (inFrame_tensor s A Ω p)
    ?_ ((vacuum_packet_iff s A p).mpr hp)
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  exact hne.mono fun _ hk => vacuum_wave_deriv s A hk

#print axioms vacuumSpeed_sq
#print axioms vacuumSpeed_ne
#print axioms vacuum_wave_deriv
#print axioms vacuum_wave_lip
#print axioms vacuum_packet_iff
#print axioms vacuum_packet_deriv

end ADM.Gowdy.VolumeUV
