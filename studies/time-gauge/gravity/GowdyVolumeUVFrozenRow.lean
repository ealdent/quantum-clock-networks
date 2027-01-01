import GowdyVolumeUVFrozenRowBase
import GowdyVolumeUVSiteBound
import GowdyVolumeUVSmoothJac
import GowdyVolumeUVFrozenUnit

/-! # The strong instantaneous row equation

At any evolution time the frozen spinor has the same value and velocity
as the time-dependent system freshly launched at the freezing time.
The differentiable squeezed-state map transfers this identity to Hilbert
space, where the time-dependent system already satisfies the row equation.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Weyl (phase)
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

/-- The Jacobi operator is evaluated at `b`, while the group parameter `t`
can be any real time. -/
theorem frozen_strong {w : ℝ} (hw : w ≠ 0) (b : ℝ) (z : Labels) (t : ℝ) :
    HasDerivAt (fun u => fixedSite (shearRate w b) u (ray z))
      (∑' j : ℕ, smoothRow w b (fixedSite (shearRate w b) t (ray z)) j • ket j) t := by
  let g := shearRate w b
  let p := spinor g t z.val
  have hd : ‖p.1‖^2 - ‖p.2‖^2 = 1 := spinor_det g t z
  have hsq : DifferentiableAt ℝ (fun q : ℂ × ℂ => squeezed q.1 q.2) p :=
    (squeezed_analytic hd).differentiableAt.restrictScalars ℝ
  have hinv : (g : ℂ)⁻¹ = (w:ℂ)*(Real.exp b:ℂ) :=
    inv_eq_of_mul_eq_one_right (shear_mul_c hw b)
  have hf := (du g t z.val).prodMk (dv g t z.val)
  rw [hinv] at hf
  have hs := spin_evolves hw b p
  have hr := (hs.du b).prodMk (hs.dv b)
  simp only [spin_self] at hr
  have hy := hsq.hasFDerivAt.comp_hasDerivAt t hf
  have hx := hsq.hasFDerivAt.comp_hasDerivAt_of_eq b hr (spin_self w b p).symm
  have hj := (hs.jacobi (b := b) (by rw [spin_self]; exact hd)).strong
  simp only [spin_self] at hj
  simp only [fixedSite_ray]
  exact hy.congr_deriv (hx.unique hj)

#print axioms frozen_strong

end ADM.Gowdy.VolumeUV.Frozen
