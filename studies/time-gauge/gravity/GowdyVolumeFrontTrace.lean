import GowdyVolumeFrontMotion

/-! # Local current estimate for packets of unit momentum width

The endpoint r nearest zero is used on either half of the momentum
line. The residual x − rz is small for x(k) = k z(k). Its local trace
is controlled by the width alone, independently of the carrier.
-/
noncomputable section
namespace ADM.Gowdy.VolumeFront
open History Filter MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape
open VolumeCurrent VolumePack
open ArealFourier (fourier)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {x z : Kin E} {a b t c s D R : ℝ}

variable {r : ℝ}

def Endpoint (s r : ℝ) : Prop := (0 < s ∧ r = s) ∨ (s+1 < 0 ∧ r = s+1)

theorem endpoint_nonzero (h : Endpoint s r) : 0 < |r| := by
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact abs_pos.mpr h.ne'
  · exact abs_pos.mpr h.ne

theorem endpoint_bound (h : Endpoint s r) {k : ℝ} (hk : k ∈ Icc s (s+1)) :
    (|r|+1) * |k-r| ≤ |k| := by
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · rw [abs_of_pos h,abs_of_nonneg (sub_nonneg.mpr hk.1),abs_of_pos (h.trans_le hk.1)]
    nlinarith only [mul_le_mul_of_nonneg_left hk.2 h.le]
  · rw [abs_of_neg h,abs_of_nonpos (sub_nonpos.mpr hk.2),abs_of_neg (hk.2.trans_lt h)]
    nlinarith only [mul_le_mul_of_nonneg_left hk.1 (neg_nonneg.mpr h.le)]

omit [CompleteSpace E] in
theorem residual_support (hx : OnInterval s x) (hz : OnInterval s z) (r : ℝ) :
    OnInterval s (x - (r:ℂ) • z) := by
  filter_upwards [hx,hz,Lp.coeFn_sub x ((r:ℂ) • z),Lp.coeFn_smul (r:ℂ) z]
    with k hk he h₁ h₂ hm
  rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,hk hm,he hm,smul_zero,sub_zero]

omit [CompleteSpace E] in
theorem residual_bound (h : Endpoint s r) (hx : OnInterval s x)
    (hz : OnInterval s z) (he : TimesK z x) :
    (|r|+1) * ‖x - (r:ℂ) • z‖ ≤ ‖x‖ := by
  have hp : 0 < |r|+1 := by positivity
  let y := x - (r:ℂ) • z
  have h' : ‖(|r|+1) • y‖ ≤ ‖x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hx,hz,he,Lp.coeFn_smul (|r|+1) y,Lp.coeFn_sub x ((r:ℂ) • z),
      Lp.coeFn_smul (r:ℂ) z] with k hk hz' he' h₁ h₂ h₃
    rw [h₁,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    unfold y
    rw [h₂,Pi.sub_apply,h₃,Pi.smul_apply]
    by_cases hm : k ∈ Icc s (s+1)
    · rw [← he',← sub_smul,← Complex.ofReal_sub,norm_smul,norm_smul,Complex.norm_real,
        Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (endpoint_bound h hm) (norm_nonneg _)
    · rw [hk hm,hz' hm,smul_zero,sub_zero,norm_zero,mul_zero]
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at h'

theorem trace_bound (h : Endpoint s r) (hx : OnInterval s x)
    (hz : OnInterval s z) (he : TimesK z x) (c : ℝ) :
    (|r|+1)^2 * ‖T (|s|+1) c x - (r:ℂ) • T (|s|+1) c z‖^2 ≤
      ‖x‖^2 / (2*Real.pi) := by
  rw [← map_smul,← map_sub]
  have hq := (residual_support hx hz r).trace_sq c
  have hn := pow_le_pow_left₀ (by positivity) (residual_bound h hx hz he) 2
  refine (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans ?_
  rw [← mul_div_assoc,← mul_pow]
  exact div_le_div_of_nonneg_right hn (by positivity)

omit [CompleteSpace E] [InnerProductSpace ℂ E] in
private theorem comparison (u v : E) {d : ℝ} (hd : 0 ≤ d) :
    (d+1) * (‖u‖^2 - ‖v‖^2) ≤ ‖u‖^2 + d*(d+1)*‖u-v‖^2 := by
  have ha : ‖u‖ ≤ ‖v‖ + ‖u-v‖ := by
    simpa only [norm_sub_rev v u] using norm_le_norm_add_norm_sub v u
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2) hd
  nlinarith only [ht,sq_nonneg (‖v‖ - d * ‖u-v‖)]

def deficit (d : ℝ) : ℝ := (2*d+1) / (2*Real.pi*(d+1)^2)

theorem local_deficit (h : Endpoint s r) (hx : OnInterval s x)
    (hz : OnInterval s z) (he : TimesK z x) (c : ℝ) :
    ‖T (|s|+1) c x‖^2 - r^2 * ‖T (|s|+1) c z‖^2 ≤ deficit |r| * ‖x‖^2 := by
  have hp : 0 < |r|+1 := by positivity
  have h₁ := comparison (T (|s|+1) c x) ((r:ℂ) • T (|s|+1) c z) (abs_nonneg r)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (hx.trace_sq c) hp.le
  have h₃ := mul_le_mul_of_nonneg_left (trace_bound h hx hz he c) (abs_nonneg r)
  refine (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp ?_
  refine le_trans (b := (2*|r|+1) * (‖x‖^2 / (2*Real.pi))) ?_ (le_of_eq ?_)
  · linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,h₂,h₃]
  rw [deficit]
  field_simp

theorem deficit_nonneg (h : 0 ≤ s) : 0 ≤ deficit s := by
  rw [deficit]
  positivity

theorem deficit_le (h : 0 < s) : deficit s ≤ 1 / (Real.pi * s) := by
  rw [deficit]
  field_simp
  nlinarith


#print axioms Endpoint
#print axioms endpoint_nonzero
#print axioms endpoint_bound
#print axioms residual_support
#print axioms residual_bound
#print axioms trace_bound
#print axioms deficit
#print axioms local_deficit
#print axioms deficit_nonneg
#print axioms deficit_le
end ADM.Gowdy.VolumeFront
