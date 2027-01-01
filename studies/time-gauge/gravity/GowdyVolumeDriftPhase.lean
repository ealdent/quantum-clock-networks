import GowdyVolumePack
import GowdyVolumeTightShift

/-! # The reciprocal phase on a unit momentum interval -/
noncomputable section
namespace ADM.Gowdy.VolumeDrift
open History Filter MeasureTheory Set VolumeFlow VolumePack VolumeTight
open ArealFourier (fourier)
open ArealFree (W)
open Weyl (phase)
open VolumeSubtract (mass run)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x y : Kin E} {s t c d k : ℝ}

theorem phase_le (p q : ℝ) : ‖phase p - phase q‖ ≤ |p-q| := by
  have hd (x : ℝ) : HasDerivAt phase (phase x * ((1:ℂ) * Complex.I)) x := by
    simpa only [Complex.ofReal_one] using VolumeSubtract.phase_deriv (hasDerivAt_id' x)
  have he := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (C := (1:ℝ)) (f := phase) (fun x _ => (hd x).differentiableAt)
    (fun x _ => by rw [(hd x).deriv,norm_mul,Weyl.phase_norm,one_mul,one_mul,Complex.norm_I])
    (mem_univ q) (mem_univ p)
  simpa only [Real.norm_eq_abs,one_mul] using he

theorem phase_error (hs : 0 < s) (hk : k ∈ Icc s (s+1)) (t : ℝ) :
    -t/k - (-2*t/s + t/s^2*k) = -(t/s^2) * (k-s)^2 / k := by
  have hp := hs.trans_le hk.1
  field_simp
  ring

theorem phase_bound (hs : 0 < s) (hk : k ∈ Icc s (s+1)) (t : ℝ) :
    ‖phase (-t/k) - phase (-2*t/s + t/s^2*k)‖ ≤ |t/s^2| / s := by
  refine (phase_le _ _).trans ?_
  have hp := hs.trans_le hk.1
  have hq : (k-s)^2 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hk.1)
    (by linarith only [hk.2])
  rw [phase_error hs hk,abs_div,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (k-s)),abs_of_pos hp]
  exact div_le_div₀ (abs_nonneg _) (mul_le_of_le_one_right (abs_nonneg _) hq) hs hk.1

def translated (s t : ℝ) (x : Kin E) : Kin E :=
  phase (-2*t/s) • W 0 (t/s^2) x

omit [CompleteSpace E] in
theorem translated_norm (s t : ℝ) (x : Kin E) : ‖translated s t x‖ = ‖x‖ := by
  rw [translated,norm_smul,Weyl.phase_norm,one_mul,LinearIsometryEquiv.norm_map]

omit [CompleteSpace E] in
theorem translated_ae (s t : ℝ) (x : Kin E) :
    ⇑(translated s t x) =ᵐ[volume] fun k => phase (-2*t/s + t/s^2*k) • x k := by
  filter_upwards [Lp.coeFn_smul (phase (-2*t/s)) (W 0 (t/s^2) x),ArealFree.W_ae 0 (t/s^2) x]
    with k h₁ h₂
  rw [translated,h₁,Pi.smul_apply,h₂,zero_div,sub_zero,smul_smul,Weyl.phase_add]

theorem run_bound (hs : 0 < s) (hx : OnInterval s x) (t : ℝ) :
    ‖run t x - phase (-2*t/s) • W 0 (t/s^2) x‖ ≤ |t/s^2| / s * ‖x‖ := by
  have he : ‖run t x - translated s t x‖ ≤ ‖(|t/s^2| / s) • x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hx,VolumeSubtract.run_ae t x,translated_ae s t x,
      Lp.coeFn_sub (run t x) (translated s t x),Lp.coeFn_smul (|t/s^2| / s) x]
      with k hk h₁ h₂ h₃ h₄
    rw [h₃,Pi.sub_apply,h₁,h₂,← sub_smul,h₄,Pi.smul_apply,norm_smul,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |t/s^2| / s)]
    by_cases h : k ∈ Icc s (s+1)
    · exact mul_le_mul_of_nonneg_right (phase_bound hs h t) (norm_nonneg _)
    · simp [hk h]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |t/s^2| / s)] at he
  exact he


#print axioms phase_le
#print axioms phase_error
#print axioms phase_bound
#print axioms translated
#print axioms translated_norm
#print axioms translated_ae
#print axioms run_bound
end ADM.Gowdy.VolumeDrift
