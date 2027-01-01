import GowdyVolumeUVGeoVac
import GowdyVolumeUVConcentration
import GowdyVolumeUVGainBase

/-! # Vacuum resolution bounds for physical volume windows -/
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

open VolumeUVZeno (P P_idem P_ae P_le)
open VolumeUVGain (P_eq_tensor envelope)
open ArealWindow (event event_le event_inner event_idem)
variable {l u : ℝ} {S : Set ℝ} {p : Weyl.H}

theorem geoLaw_Ioc (b : ℝ) (hp : ‖p‖ = 1) (h : l ≤ u) :
    (geoLaw b (tensor p Ω)).real (Ioc l u) ≤ (u-l)/(Real.exp 1 * shearScale b) := by
  letI := law_probability (x := Weyl.fourier p) (by simpa using hp)
  rw [geoLaw_vacuum]
  exact VolumeUVGamma.conv_noise_Ioc _ (shearScale_pos b) h

theorem geoLaw_Icc (b : ℝ) (hp : ‖p‖ = 1) (h : l ≤ u) :
    (geoLaw b (tensor p Ω)).real (Icc l u) ≤ (u-l)/(Real.exp 1 * shearScale b) := by
  letI := law_probability (x := Weyl.fourier p) (by simpa using hp)
  rw [geoLaw_vacuum]
  exact VolumeUVGamma.conv_noise_Icc _ (shearScale_pos b) h

def geometricFourier (b : ℝ) : Op State := (frame b).symm.trans fourier

theorem geoLaw_event (b : ℝ) (x : State) (hS : MeasurableSet S) :
    (geoLaw b x).real S = ‖event hS (geometricFourier b x)‖^2 := by
  rw [Measure.real,geoLaw,law_apply hS,ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

theorem vacuum_window (b : ℝ) (h : l ≤ u) (x : State) :
    ‖event (measurableSet_Icc (a := l) (b := u)) (geometricFourier b (P Ω x))‖ ≤
      Real.sqrt ((u-l)/(Real.exp 1 * shearScale b)) * ‖P Ω x‖ := by
  by_cases hx : P Ω x = 0
  · simp [hx]
  let f := VolumeUVGain.envelope Ω x
  have he : ‖P Ω x‖ = ‖f‖ := by rw [P_eq_tensor,tensor_norm,vacuum_unit,mul_one]
  have hf : 0 < ‖f‖ := by rw [← he]; exact norm_pos_iff.mpr hx
  let z : ℂ := (‖f‖:ℂ)⁻¹
  have hz : ‖z‖ = ‖f‖⁻¹ := by simp [z]
  have hn : ‖z • f‖ = 1 := by rw [norm_smul,hz,inv_mul_cancel₀ hf.ne']
  have ht : tensor (z • f) Ω = z • P Ω x := by
    rw [P_eq_tensor]
    apply Lp.ext
    filter_upwards [tensor_ae (z • f) Ω,Lp.coeFn_smul z f,Lp.coeFn_smul z (tensor f Ω),
      tensor_ae f Ω] with k hz' hk ht hv
    rw [hz',hk,Pi.smul_apply,smul_eq_mul,mul_smul]
    change _ = (z • tensor f Ω) k
    rw [ht,Pi.smul_apply,hv]
  have hsq := geoLaw_Icc b hn h
  rw [geoLaw_event _ _ measurableSet_Icc,ht,map_smul,map_smul,norm_smul,hz] at hsq
  rw [he,mul_comm,← inv_mul_le_iff₀ hf]
  exact Real.le_sqrt_of_sq_le hsq

#print axioms geoLaw_Ioc
#print axioms geoLaw_Icc
#print axioms geoLaw_event
#print axioms vacuum_window

end ADM.Gowdy.VolumeUV
