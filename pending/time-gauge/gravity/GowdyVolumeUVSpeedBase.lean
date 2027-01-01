import GowdyVolumeUVReverseBase
import GowdyVolumeDetectPhase

/-! # Finite endpoint phase rates on the occupied band -/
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
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)
open Product (site)
open ArealFree (lift)

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ} {A K : ℝ} {f : Weyl.H}

/-- A uniform first-order bound only where the scale packet is nonzero. -/
def FiniteRate (L : ℝ → ℝ → ℂ) (A : ℝ) (f : Weyl.H) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ᵐ k : ℝ, f k ≠ 0 →
    ‖L (A+h) k * conj (L A k) - 1‖ ≤ R*|h|

theorem affine_rate (hs : ∀ᵐ k : ℝ, K < |k| → f k = 0) (s A : ℝ) :
    FiniteRate (fun t k => phase (k*(s*t))) A f := by
  refine ⟨|K| * |s|,by positivity,Eventually.of_forall fun h => ?_⟩
  filter_upwards [hs] with k hk hn
  have hb : |k| ≤ |K| := (le_of_not_gt (mt hk hn)).trans (le_abs_self _)
  have he : phase (k*(s*(A+h))) * conj (phase (k*(s*A))) = phase (k*s*h) := by
    rw [show conj (phase (k*(s*A))) = phase (-(k*(s*A))) from Weyl.phase_star _,← phase_add]
    congr 1
    ring
  rw [he]
  refine (VolumeDetect.phase_upper _).trans ?_
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) (abs_nonneg _)

theorem phased_error {z w : ℂ} {s C R : ℝ}
    (hz : ‖z‖ = 1) (hr : ‖z-1‖ ≤ R) (hw : ‖w-phase s‖ ≤ C) :
    ‖z*w-phase s‖ ≤ C+R := by
  have he : z*w-phase s = z*(w-phase s)+(z-1)*phase s := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,hz,phase_norm,mul_one,one_mul]
  exact add_le_add hw hr

def drift (A h : ℝ) (m : ℕ) := delta A (A+h) * «partial» m

#print axioms FiniteRate
#print axioms affine_rate
#print axioms phased_error
#print axioms drift

end ADM.Gowdy.VolumeUV
