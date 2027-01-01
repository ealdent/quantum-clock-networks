import GowdyVolumeUVGaussianFid
import GowdyVolumeUVGaussianIneq
import GowdyVolumeUVGaussianRead

/-! # A Gaussian volume effect controls fidelity at fixed momentum modulus -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.GeometryTest
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History (Kin shift shift_ae)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open ArealWindow (law)
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
open Weyl (vacuum prefactor)
open Product (Op)

theorem loss_le {x : Weyl.H} (hx : ∀ᵐ k : ℝ, ‖x k‖ = ‖vacuum k‖) :
    1 - ‖⟪vacuum,x⟫_ℂ‖^2 ≤ 2 * (accept vacuum - accept x) := by
  rw [fidelity,accept_eq,accept_eq,← integral_sub (integrable_accept vacuum)
    (integrable_accept x),← integral_const_mul]
  apply integral_mono_ae (integrable_fidelity x)
    (((integrable_accept vacuum).sub (integrable_accept x)).const_mul 2)
  filter_upwards [fiber_integrable x] with t ht
  rw [Pi.sub_apply,← mul_sub,← mul_assoc,← loss_integral,← integral_const_mul]
  apply integral_mono_ae ht ((loss_integrable x t).const_mul _)
  filter_upwards [loss_nonneg hx t] with k hk
  exact mul_le_mul_of_nonneg_right (shape_le k t) hk

theorem accept_le {x : Weyl.H} (hx : ∀ᵐ k : ℝ, ‖x k‖ = ‖vacuum k‖) :
    accept x ≤ accept vacuum := by
  have h : ‖x‖ = 1 := (le_antisymm (Lp.norm_le_norm_of_ae_le (hx.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hx.mono fun _ h => h.ge))).trans Weyl.vacuum_norm
  have h' := norm_inner_le_norm (𝕜 := ℂ) vacuum x
  rw [h,Weyl.vacuum_norm,one_mul] at h'
  nlinarith [loss_le hx,norm_nonneg (⟪vacuum,x⟫_ℂ)]

theorem equality {x : Weyl.H} (hx : ∀ᵐ k : ℝ, ‖x k‖ = ‖vacuum k‖)
    (he : accept x = accept vacuum) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ x = z • vacuum := by
  have hn : ‖x‖ = 1 := (le_antisymm (Lp.norm_le_norm_of_ae_le (hx.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hx.mono fun _ h => h.ge))).trans Weyl.vacuum_norm
  have h : ‖⟪vacuum,x⟫_ℂ‖ = 1 := by
    have hb := norm_inner_le_norm (𝕜 := ℂ) vacuum x
    rw [hn,Weyl.vacuum_norm] at hb
    nlinarith [loss_le hx,norm_nonneg (⟪vacuum,x⟫_ℂ)]
  refine ⟨_,h,sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜 := ℂ),norm_smul,hn,h,Weyl.vacuum_norm,inner_smul_right,
    ← inner_conj_symm (𝕜 := ℂ) x,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  norm_num

#print axioms loss_le
#print axioms accept_le
#print axioms equality

end ADM.Gowdy.VolumeUV.GeometryTest
