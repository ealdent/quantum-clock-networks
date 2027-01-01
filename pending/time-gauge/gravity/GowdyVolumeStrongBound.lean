import GowdyVolumeChannel
import GowdyVolumeDriftPhase

/-! # Uniform tracking estimate from a bound on energy fluctuations and action error -/
noncomputable section
namespace ADM.Gowdy.VolumeStrong
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumePhase VolumeChannel
open Weyl (phase)
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem bound (A : Model E) (v : E) {s p t ε D H d h : ℝ}
    (hs : 0 < s) (hp : -s/2 ≤ p) (hv : ‖v‖ = 1) (ht : |t| ≤ h)
    (hε : 0 ≤ ε) (he : ∀ r ∈ uIcc 0 t, residual A v s r ≤ ε)
    (hd : |action A v s t - d| ≤ D) (hH : |d| ≤ H) :
    ‖U A (s+p) 0 t v - phase (p*d) • U A s 0 t v‖ ≤
      2*|p| * h*ε + (2*|p| * D + 2*|p|^2/s*H) := by
  have hh := (abs_nonneg t).trans ht
  have hr : 0 < s+p := by linarith
  have h₁ : |s*p/(s+p)| ≤ 2*|p| := by
    rw [abs_div,abs_mul,abs_of_pos hs,abs_of_pos hr,div_le_iff₀ hr]
    nlinarith [mul_le_mul_of_nonneg_right hp (abs_nonneg p)]
  have h₂ : |s*p/(s+p)-p| ≤ 2*|p|^2/s := by
    rw [show s*p/(s+p)-p = -(p^2)/(s+p) by field_simp;ring,abs_div,abs_neg,abs_pow,
      abs_of_pos hr,div_le_div_iff₀ hr hs]
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg |p|)]
  have h₃ : |s*p/(s+p)*action A v s t - p*d| ≤ 2*|p| * D + 2*|p|^2/s*H := by
    rw [show s*p/(s+p)*action A v s t - p*d =
      s*p/(s+p)*(action A v s t - d) + (s*p/(s+p)-p)*d by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    gcongr
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    ((concentration_exact A v hs.ne' hr.ne' he).trans ?_) ?_)
  · rw [mul_comm |t|]
    gcongr
  · rw [← sub_smul,norm_smul,LinearIsometryEquiv.norm_map,hv,mul_one]
    exact (VolumeDrift.phase_le _ _).trans h₃

#print axioms bound

end ADM.Gowdy.VolumeStrong
