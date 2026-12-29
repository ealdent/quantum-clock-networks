import HJWidthScale
import HJFitDecay

/-! # Signed expansion rate from the subleading mode width

A reflected amplitude o(1/k) suppresses the leading state-dependent
correction. After removing the imaginary term linear in k, the entire
complex residual tends to the real expansion coefficient.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 620000

variable {a c : ℝ} {p : ℂ}
variable {ι : Type*} {l : Filter ι} {freq : ι → ℝ} {D : ι → ℂ}

theorem data_of_fast (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hd : ∀ᶠ j in l, 0 < c*(D j).im)
    (hfast : Tendsto (fun j => freq j * reflect p (D j)) l (𝓝 0)) :
    Tendsto D l (𝓝 p) := by
  have e (d : ℂ) : impedance d 0 = d := by simp [impedance, A, B]
  have h := impedance_fast hp hp' hf hd hfast (fun _ => 0)
  simp only [e] at h
  have r := (h.mul (tendsto_inv_atTop_zero.comp hf).ofReal).add_const p
  rw [zero_mul, zero_add] at r
  refine r.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with j hk
  rw [Function.comp_apply, Complex.ofReal_inv, mul_right_comm,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hk.ne'), one_mul, sub_add_cancel]

private theorem correction_identity {k : ℝ} {d : ℂ} (ha : 0 < a)
    (hp : p^2 = -1) (hk : 0 < k) (hd : 0 < c*d.im) :
    -p * scaled d (modeArg c a k) * (((|c| * a / 4:ℝ):ℂ) -
      (k:ℂ) * (impedance d (modeArg c a k) - p)) =
    (k:ℂ) * (scaled d (modeArg c a k) - p) := by
  have hc := left_ne_zero_of_mul hd.ne'
  have hd' := right_ne_zero_of_mul hd.ne'
  have hz := modeArg_pos hc ha hk
  have e : ((|c| * a / 4:ℝ):ℂ) = (k:ℂ) * (modeArg c a k:ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    rw [modeArg]
    field_simp
  have h : scaled d (modeArg c a k) ≠ 0 := by
    have hn := Complex.ofReal_ne_zero.mpr hz.ne'
    rw [scaled, y]
    exact div_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ hn) (A_nonreal _ _ hd'))
      (nonreal_ne _ _ hd')) hn
  rw [e, ← mul_sub, sub_sub_eq_add_sub, add_sub_right_comm,
      ← inverse_scaled hd' hz]
  generalize scaled d (modeArg c a k) = s at h ⊢
  field_simp
  linear_combination -(k:ℂ)*s*hp

theorem scaled_correction (ha : 0 < a) (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hd : ∀ᶠ j in l, 0 < c*(D j).im)
    (hfast : Tendsto (fun j => freq j * reflect p (D j)) l (𝓝 0)) :
    Tendsto (fun j => (freq j:ℂ) * (scaled (D j) (modeArg c a (freq j)) - p))
      l (𝓝 ((|c| * a / 4:ℝ):ℂ)) := by
  have hD := data_of_fast hp hp' hf hd hfast
  have ht := (sampled_iff hp (modeArg_top (left_ne_zero_of_mul hp'.ne') ha hf)).mpr hD
  have hr := (impedance_fast hp hp' hf hd hfast (fun j => modeArg c a (freq j))).const_sub
    ((|c| * a / 4:ℝ):ℂ)
  have h := (ht.const_mul (-p)).mul hr
  rw [neg_mul, ← sq, hp, neg_neg, one_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0), hd] with j hk hj
  exact correction_identity ha hp hk hj

theorem width_subleading (ha : 0 < a) (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hd : ∀ᶠ j in l, 0 < c*(D j).im)
    (hfast : Tendsto (fun j => freq j * reflect p (D j)) l (𝓝 0)) :
    Tendsto (fun j => modeWidth c a (freq j) (D j) -
      Complex.I * ((a^2/2:ℝ):ℂ) * (freq j:ℂ)) l (𝓝 ((c*a^3/8:ℝ):ℂ)) := by
  have hc := left_ne_zero_of_mul hp'.ne'
  have e : uvFactor c a * ((|c| * a / 4:ℝ):ℂ) = ((c*a^3/8:ℝ):ℂ) := by
    rw [uvFactor, ← Complex.ofReal_mul]
    congr 1
    field_simp
    ring
  have h := (scaled_correction ha hp hp' hf hd hfast).const_mul (uvFactor c a)
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with j hk
  rw [modeWidth_factor hc ha hk, ← uvFactor_mul hp hp']
  ring

theorem width_real_limit (ha : 0 < a) (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hd : ∀ᶠ j in l, 0 < c*(D j).im)
    (hfast : Tendsto (fun j => freq j * reflect p (D j)) l (𝓝 0)) :
    Tendsto (fun j => (modeWidth c a (freq j) (D j)).re) l (𝓝 (c*a^3/8)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp
    (width_subleading ha hp hp' hf hd hfast)
  simpa only [Function.comp_def, Complex.sub_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero] using h

theorem width_mixed_limit (ha : 0 < a) (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hd : ∀ᶠ j in l, 0 < c*(D j).im)
    (hfast : Tendsto (fun j => freq j * reflect p (D j)) l (𝓝 0)) :
    Tendsto (fun j => freq j * ((modeWidth c a (freq j) (D j)).re /
      (2*(modeWidth c a (freq j) (D j)).im))) l (𝓝 (c*a/8)) := by
  have h := (variance_leading ha hp hp' hf (data_of_fast hp hp' hf hd hfast)).mul
    (width_real_limit ha hp hp' hf hd hfast)
  rw [show 1/a^2 * (c*a^3/8) = c*a/8 by field_simp] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  ring

#print axioms data_of_fast
#print axioms scaled_correction
#print axioms width_subleading
#print axioms width_real_limit
#print axioms width_mixed_limit
end ADM.Quantum.HJ.Riccati
