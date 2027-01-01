import GowdyVolumeUVInferBase

/-! # A shrinking time separation reads the reciprocal momentum phase -/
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
open VolumeUVComm (tensor_exists)

variable {U : ℝ → ℝ → Op State}

def readProbe (U : ℝ → ℝ → Op State) (p : ℝ) (n : ℕ) : Op State :=
  transported U (readTime 0 p n) 0 n R

theorem Propagates.read_ae (h : Propagates U) (p : ℝ) (f : Weyl.H) (n : ℕ) :
    ∀ᵐ k : ℝ, readProbe U p n (tensor f Ω) k =
      f k • site ground n (rotated k (readTime 0 p n) 0 n R) Ω := by
  filter_upwards [h.transported_ae (readTime 0 p n) 0 n R (tensor f Ω), tensor_ae f Ω]
    with k hk hf
  rw [readProbe,hk,hf,map_smul]

theorem Propagates.read_limit (h : Propagates U) (p : ℝ) (f : Weyl.H) :
    ∀ᵐ k : ℝ, Tendsto (fun n : ℕ => ‖readProbe U p n (tensor f Ω) k -
      (phase (p/k)*f k) • excite n Ω‖) atTop (𝓝 0) := by
  filter_upwards [k_nonzero,ae_all_iff.mpr (h.read_ae p f)] with k hk hn
  have hs := (high_read_time 0 p hk).const_mul ‖f k‖
  rw [mul_zero] at hs
  refine hs.congr' ?_
  filter_upwards with n
  rw [hn n,mul_comm (phase _),← smul_smul,← smul_sub,norm_smul]

theorem Propagates.read_norm (h : Propagates U) (p : ℝ) (f : Weyl.H) (n : ℕ) :
    ∀ᵐ k : ℝ, ‖readProbe U p n (tensor f Ω) k‖ = ‖f k‖ := by
  filter_upwards [h.read_ae p f n] with k hk
  rw [hk,norm_smul,LinearIsometryEquiv.norm_map,vacuum_unit,mul_one]

theorem Propagates.equal_tests (h : Propagates U) {t : ℝ} {f g : Weyl.H}
    (he : ∀ v : Radiation, difference U t (tensor f v) = tensor g v)
    (p : ℝ) (n : ℕ) :
    ⟪tensor f (excite n Ω),readProbe U p n (tensor f Ω)⟫_ℂ =
    ⟪tensor g (excite n Ω),readProbe U p n (tensor g Ω)⟫_ℂ := by
  rw [← (difference U t).inner_map_map (tensor f (excite n Ω)),he,readProbe,h.commutes,he]

#print axioms readProbe
#print axioms Propagates.read_ae
#print axioms Propagates.read_limit
#print axioms Propagates.read_norm
#print axioms Propagates.equal_tests

end ADM.Gowdy.VolumeUV
