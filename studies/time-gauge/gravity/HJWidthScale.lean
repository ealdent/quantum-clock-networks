import HJImitation

/-! # Ultraviolet scale from a mode width

For an admissible choice p of ±i the signed factor cancels in the
leading term. The imaginary part sets the spatial Gaussian variance.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 620000

variable {a c k : ℝ} {p : ℂ}

/-- The multiplier of k times the normalized mode profile. -/
def uvFactor (c a : ℝ) : ℂ := ((c / |c| * (a^2/2) : ℝ):ℂ)

theorem uvFactor_mul (hp : p^2 = -1) (hp' : 0 < c*p.im) (a : ℝ) :
    uvFactor c a * p = Complex.I * ((a^2/2:ℝ):ℂ) := by
  rw [uvFactor]
  rcases roots.mp hp with rfl | rfl
  · rw [Complex.I_im, mul_one] at hp'
    rw [abs_of_pos hp', div_self hp'.ne', one_mul, mul_comm]
  · rw [Complex.neg_im, Complex.I_im, mul_neg_one, neg_pos] at hp'
    rw [abs_of_neg hp', div_neg, div_self hp'.ne, neg_one_mul,
      Complex.ofReal_neg, neg_mul_neg, mul_comm]

theorem modeWidth_factor (hc : c ≠ 0) (ha : 0 < a) (hk : 0 < k) (d : ℂ) :
    modeWidth c a k d = uvFactor c a * (k:ℂ) * scaled d (modeArg c a k) := by
  rw [modeWidth_scaled hc ha hk, uvFactor, ← Complex.ofReal_mul]
  congr 2
  ring

variable {ι : Type*} {l : Filter ι} {freq : ι → ℝ} {D : ι → ℂ}

theorem width_leading (ha : 0 < a) (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hD : Tendsto D l (𝓝 p)) :
    Tendsto (fun j => modeWidth c a (freq j) (D j) / (freq j:ℂ))
      l (𝓝 (Complex.I * ((a^2/2:ℝ):ℂ))) := by
  have hc := left_ne_zero_of_mul hp'.ne'
  have h := ((sampled_iff hp (modeArg_top hc ha hf)).mpr hD).const_mul (uvFactor c a)
  rw [uvFactor_mul hp hp'] at h
  refine h.congr' ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with j hk
  rw [modeWidth_factor hc ha hk, mul_right_comm, mul_div_cancel_right₀ _
    (Complex.ofReal_ne_zero.mpr hk.ne')]

theorem width_leading_im (ha : 0 < a) (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hD : Tendsto D l (𝓝 p)) :
    Tendsto (fun j => (modeWidth c a (freq j) (D j)).im / freq j) l (𝓝 (a^2/2)) := by
  have h := Complex.continuous_im.continuousAt.tendsto.comp (width_leading ha hp hp' hf hD)
  simpa only [Function.comp_def, Complex.div_ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, zero_add, one_mul] using h

theorem variance_leading (ha : 0 < a) (hp : p^2 = -1) (hp' : 0 < c*p.im)
    (hf : Tendsto freq l atTop) (hD : Tendsto D l (𝓝 p)) :
    Tendsto (fun j => freq j * (1 / (2*(modeWidth c a (freq j) (D j)).im)))
      l (𝓝 (1 / a^2)) := by
  have h := (width_leading_im ha hp hp' hf hD).const_mul 2
  rw [show 2*(a^2/2)=a^2 by ring] at h
  rw [one_div]
  refine (h.inv₀ (pow_ne_zero _ ha.ne')).congr' (Eventually.of_forall fun j => ?_)
  dsimp only
  rw [← mul_div_assoc, inv_div, mul_one_div]

#print axioms uvFactor_mul
#print axioms modeWidth_factor
#print axioms width_leading
#print axioms width_leading_im
#print axioms variance_leading
end ADM.Quantum.HJ.Riccati
