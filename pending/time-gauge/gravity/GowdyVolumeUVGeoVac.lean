import GowdyVolumeUVGeoLaw
import GowdyVolumeUVSumCut

/-! # Geometric log volume in a regular vacuum packet has reflected Gumbel noise -/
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

def shearScale (b : ℝ) := Real.exp (-b)/(16*Real.pi)

theorem shearScale_pos (b : ℝ) : 0 < shearScale b := by
  unfold shearScale
  positivity

theorem chart_factor (b t : ℝ) (n : ℕ) :
    ⟪ground.val,atSite (-t) b n ground.val⟫_ℂ =
      phase (-((-shearScale b*t)/((n:ℝ)+1))) *
        (1 - Complex.I * (((-shearScale b*t)/((n:ℝ)+1):ℝ):ℂ))⁻¹ := by
  let r := shearRate (omega (-t) n) b
  have he : -shearScale b*t/((n:ℝ)+1) = r/2 := by
    unfold r shearScale
    rw [shearRate_omega]
    field_simp
    ring
  rw [he]
  change ⟪ket 0,centered r (ket 0)⟫_ℂ = _
  rw [centered_overlap,neg_div,Complex.ofReal_div,Complex.ofReal_ofNat,mul_div_assoc]

theorem chart_noise (b t : ℝ) :
    ⟪Ω,chart (-t) b Ω⟫_ℂ = charFun (noise (shearScale b)) t := by
  rw [noise_char]
  have ht := (tendsto_const_nhds (x := Ω)).inner (𝕜 := ℂ) (chart_tendsto (-t) b Ω)
  refine tendsto_nhds_unique ht ((centered_product (-shearScale b*t)).congr fun N => ?_)
  rw [Ω,cutoff_vacuum]
  exact Finset.prod_congr rfl fun n _ => (chart_factor b t n).symm

theorem geoLaw_vacuum (b : ℝ) (p : Weyl.H) :
    geoLaw b (tensor p Ω) = law (Weyl.fourier p) ∗ noise (shearScale b) := by
  letI := law_finite (Weyl.fourier p)
  haveI : IsFiniteMeasure (geoLaw b (tensor p Ω)) := law_finite _
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_conv,geoLaw_tensor_char,chart_noise]

theorem geoLaw_cdf (b : ℝ) (x : State) (c : ℝ) :
    (geoLaw b x).real (Iic c) = geo b x c := by
  rw [Measure.real,geoLaw,law_apply measurableSet_Iic,ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

theorem geoLaw_probability (b : ℝ) {x : State} (hx : ‖x‖ = 1) :
    IsProbabilityMeasure (geoLaw b x) := by
  apply law_probability
  simpa only [LinearIsometryEquiv.norm_map] using hx

#print axioms shearScale_pos
#print axioms chart_factor
#print axioms chart_noise
#print axioms geoLaw_vacuum
#print axioms geoLaw_cdf
#print axioms geoLaw_probability

end ADM.Gowdy.VolumeUV
