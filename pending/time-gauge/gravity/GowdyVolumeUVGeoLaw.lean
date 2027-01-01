import GowdyArealScalingBase
import GowdyVolumeUVFrameBase
import GowdyVolumeUVGumbel
import GowdyVolumeUVGammaProd

/-! # The physical log-volume law as a shifted overlap in the regular frame -/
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

open History (shift shift_ae)
open ArealWindow (law law_apply law_univ law_probability)
open ArealScaling (law_finite char_law)
open VolumeUVGamma (noise noise_char centered_product)
open scoped ENNReal

theorem char_space {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (x : Kin E) (t : ℝ) :
    charFun (law (fourier x)) t = ⟪x,shift (-t) x⟫_ℂ := by
  rw [char_law,← fourier.inner_map_map x (shift (-t) x),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ArealFourier.fourier_shift_ae (-t) x] with q hq
  rw [hq,inner_smul_right,inner_self_eq_norm_sq_to_K,neg_neg]
  rfl

theorem frame_shift (b t : ℝ) (x : State) :
    frame b (shift t ((frame b).symm x)) = ArealFree.lift (chart t b) (shift t x) := by
  apply Lp.ext
  filter_upwards [frame_ae b (shift t ((frame b).symm x)),shift_ae t ((frame b).symm x),
    Weyl.shift_ae t (show ⇑((frame b).symm x) =ᵐ[volume] fun k => (chart k b).symm (x k)
      from frame_symm_ae b x),ArealFree.lift_ae (chart t b) (shift t x),shift_ae t x]
    with k hf ht hu hh hx
  rw [hf,ht,hu,hh,hx,chart_symm,chart_add,show k + -(k-t) = t by ring]

def geoLaw (b : ℝ) (x : State) : Measure ℝ := law (fourier ((frame b).symm x))

theorem geoLaw_char (b t : ℝ) (x : State) :
    charFun (geoLaw b x) t = ⟪x,ArealFree.lift (chart (-t) b) (shift (-t) x)⟫_ℂ := by
  rw [geoLaw,char_space,← (frame b).inner_map_map ((frame b).symm x)
    (shift (-t) ((frame b).symm x)),LinearIsometryEquiv.apply_symm_apply,frame_shift]

theorem geoLaw_tensor_char (b t : ℝ) (p : Weyl.H) (v : Radiation) :
    charFun (geoLaw b (tensor p v)) t =
      charFun (law (Weyl.fourier p)) t * ⟪v,chart (-t) b v⟫_ℂ := by
  rw [geoLaw_char,← ArealFourier.fourier_scalar,char_space,← ArealFree.W_shift,
    ArealFourier.W_tensor,ArealFourier.lift_tensor,ArealFourier.tensor_inner,
    ← ArealFree.W_scalar,ArealFree.W_shift]

#print axioms char_space
#print axioms frame_shift
#print axioms geoLaw
#print axioms geoLaw_char
#print axioms geoLaw_tensor_char

end ADM.Gowdy.VolumeUV
