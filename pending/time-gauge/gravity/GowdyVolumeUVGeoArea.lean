import GowdyVolumeUVGeoWindow
import GowdyVolumeUVNoiseOpt
import GowdyVolumeUVNoiseStrict
import GowdyVolumeUVNoisePacket

/-! # Sharp resolution and identifiability from prepared geometric histograms -/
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
open VolumeUVGain (P_eq_tensor)
open ArealWindow (event event_le event_inner event_idem)
variable {l u : ℝ} {S : Set ℝ} {p : Weyl.H}

theorem geo_optimal (b : ℝ) {B : ℝ}
    (h : ∀ p : Weyl.H, ‖p‖ = 1 → ∀ l u : ℝ, l ≤ u →
      (geoLaw b (tensor p Ω)).real (Ioc l u) ≤ B * (u-l)) :
    1/(Real.exp 1 * shearScale b) ≤ B := by
  apply VolumeUVGamma.physical_optimal (shearScale_pos b)
  intro p hp l u hlu
  rw [← geoLaw_vacuum]
  exact h p hp l u hlu

theorem geo_deconvolve (b : ℝ) (p q : Weyl.H) :
    geoLaw b (tensor p Ω) = geoLaw b (tensor q Ω) ↔
      law (Weyl.fourier p) = law (Weyl.fourier q) := by
  haveI := law_finite (Weyl.fourier p)
  haveI := law_finite (Weyl.fourier q)
  rw [geoLaw_vacuum,geoLaw_vacuum]
  refine ⟨fun he => Measure.ext_of_charFun (funext fun t => ?_),fun he => by rw [he]⟩
  have hx := congrArg (fun M : Measure ℝ => charFun M t) he
  simp only [charFun_conv] at hx
  exact mul_right_cancel₀ (VolumeUVGamma.noise_char_ne _ _) hx

theorem shearScale_anti : StrictAnti shearScale := by
  intro a b hab
  exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (neg_lt_neg hab)) (by positivity)

theorem geo_char_strict {a b t : ℝ} (hab : a < b) (ht : t ≠ 0)
    (hp : charFun (law (Weyl.fourier p)) t ≠ 0) :
    ‖charFun (geoLaw a (tensor p Ω)) t‖ < ‖charFun (geoLaw b (tensor p Ω)) t‖ := by
  rw [geoLaw_tensor_char,geoLaw_tensor_char,chart_noise,chart_noise,norm_mul,norm_mul]
  exact mul_lt_mul_of_pos_left (VolumeUVGamma.noise_char_lt (shearScale_pos b)
    (shearScale_anti hab) ht) (norm_pos_iff.mpr hp)

theorem packet_char_ne (hp : p ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ charFun (law (Weyl.fourier p)) t ≠ 0 := by
  have hc : Continuous (fun t : ℝ => ⟪p,shift (-t) p⟫_ℂ) :=
    continuous_const.inner (History.shift_joint.comp (continuous_id.neg.prodMk continuous_const))
  have hn : ⟪p,shift (-(0:ℝ)) p⟫_ℂ ≠ 0 := by
    rw [neg_zero,History.shift_zero,Ne,inner_self_eq_zero]
    exact hp
  have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), ⟪p,shift (-t) p⟫_ℂ ≠ 0 :=
    (hc.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,he⟩ := (ht.and he).exists
  refine ⟨t,ht,?_⟩
  rw [← ArealFourier.fourier_scalar,char_space]
  exact he

theorem geo_area_iff (hp : p ≠ 0) (a b : ℝ) :
    geoLaw a (tensor p Ω) = geoLaw b (tensor p Ω) ↔ a = b := by
  refine ⟨fun he => ?_,fun h => by rw [h]⟩
  obtain ⟨t,ht,hm⟩ := packet_char_ne hp
  rcases lt_trichotomy a b with hab|hab|hab
  · have h := geo_char_strict hab ht hm
    rw [he] at h
    exact (lt_irrefl _ h).elim
  · exact hab
  · have h := geo_char_strict hab ht hm
    rw [he] at h
    exact (lt_irrefl _ h).elim

theorem geo_ambiguous (a b : ℝ) :
    ∃ p q : Weyl.H, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ geoLaw a (tensor p Ω) = geoLaw b (tensor q Ω) := by
  obtain ⟨p,hp,he⟩ := VolumeUVGamma.noise_packet (shearScale_pos b)
  obtain ⟨q,hq,hf⟩ := VolumeUVGamma.noise_packet (shearScale_pos a)
  refine ⟨p,q,hp,hq,?_⟩
  rw [geoLaw_vacuum,geoLaw_vacuum,he,hf,Measure.conv_comm]

#print axioms geo_optimal
#print axioms geo_deconvolve
#print axioms shearScale_anti
#print axioms geo_char_strict
#print axioms packet_char_ne
#print axioms geo_area_iff
#print axioms geo_ambiguous

end ADM.Gowdy.VolumeUV
