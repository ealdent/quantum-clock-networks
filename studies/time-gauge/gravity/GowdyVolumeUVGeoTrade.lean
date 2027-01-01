import GowdyVolumeUVGeoWindow
import GowdyVolumeUVPacketBase

/-! # Geometric localization requires excitation for any state in this sector -/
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

theorem two_event_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y z : E} {d : ℝ} (hx : ‖x‖ = 1) (hd : 0 ≤ d)
    (hy : ⟪x,y⟫_ℂ = ⟪y,y⟫_ℂ) (hz : ⟪x,z⟫_ℂ = ⟪z,z⟫_ℂ)
    (he : ‖⟪y,z⟫_ℂ‖ ≤ d * ‖y‖ * ‖z‖) :
    ‖y‖^2 + ‖z‖^2 ≤ 1+d := by
  have hl : ‖y‖^2 + ‖z‖^2 ≤ ‖y+z‖ := by
    have h := (Complex.re_le_norm ⟪x,y+z⟫_ℂ).trans (norm_inner_le_norm _ _)
    rw [inner_add_right,hy,hz,Complex.add_re,hx,one_mul] at h
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact h
  have hm := pow_le_pow_left₀ (by positivity) hl 2
  rw [norm_add_sq (𝕜 := ℂ)] at hm
  have hr : RCLike.re ⟪y,z⟫_ℂ ≤ d * ‖y‖ * ‖z‖ := (Complex.re_le_norm _).trans he
  by_contra! hn
  have hs := mul_pos (show 0 < ‖y‖^2+‖z‖^2 by linarith)
    (sub_pos.mpr hn)
  nlinarith only [hs,hm,hr,mul_nonneg hd (sq_nonneg (‖y‖ - ‖z‖))]

theorem vacuum_proj_inner (x y : State) : ⟪P Ω x,y⟫_ℂ = ⟪x,P Ω y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [P_ae Ω x,P_ae Ω y] with k hx hy
  rw [hx,hy,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

theorem vacuum_complement (x : State) :
    ‖P Ω x‖^2 + ‖reject x‖^2 = ‖x‖^2 := by
  have he : ⟪P Ω x,reject x⟫_ℂ = 0 := by
    change ⟪P Ω x,x - P Ω x⟫_ℂ = 0
    rw [vacuum_proj_inner,map_sub,P_idem vacuum_unit,sub_self,inner_zero_right]
  have hr : P Ω x + reject x = x := add_sub_cancel _ _
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ he
  rw [hr] at h
  simpa only [pow_two] using h.symm

theorem joint_bound (b : ℝ) (h : l ≤ u) {x : State} (hx : ‖x‖ = 1) :
    ‖P Ω x‖^2 + (geoLaw b x).real (Icc l u) ≤
      1 + Real.sqrt ((u-l)/(Real.exp 1 * shearScale b)) := by
  let U := geometricFourier b
  let H := measurableSet_Icc (a := l) (b := u)
  rw [geoLaw_event _ _ H,← U.norm_map (P Ω x)]
  refine two_event_bound (x := U x) ((U.norm_map x).trans hx) (Real.sqrt_nonneg _) ?_ ?_ ?_
  · rw [U.inner_map_map,U.inner_map_map,vacuum_proj_inner,P_idem vacuum_unit]
  · rw [event_inner,event_idem]
  · have he : ⟪U (P Ω x),event H (U x)⟫_ℂ =
        ⟪event H (U (P Ω x)),event H (U x)⟫_ℂ := by
      rw [event_inner,event_idem]
    rw [he,U.norm_map (P Ω x)]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (vacuum_window b h x) (norm_nonneg _))

theorem volume_excitation (b : ℝ) (h : l ≤ u) {x : State} (hx : ‖x‖ = 1) :
    (geoLaw b x).real (Icc l u) ≤
      ‖reject x‖^2 + Real.sqrt ((u-l)/(Real.exp 1 * shearScale b)) := by
  have hc := vacuum_complement x
  rw [hx,one_pow] at hc
  linarith only [joint_bound b h hx,hc]

#print axioms two_event_bound
#print axioms vacuum_proj_inner
#print axioms vacuum_complement
#print axioms joint_bound
#print axioms volume_excitation

end ADM.Gowdy.VolumeUV
