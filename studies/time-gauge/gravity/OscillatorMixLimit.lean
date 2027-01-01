import OscillatorMixSpectators

/-! # Right derivative of a damped mixture without a moment assumption -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Mix
open TorusSpace Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology NNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2200


variable {κ t : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]

theorem weight_cont (t : ℝ) : Continuous (weight t) := by unfold weight; fun_prop

theorem exp_bound {z : ℂ} (hz : z.re ≤ 0) {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.exp ((x:ℂ)*z)‖ ≤ 1 := by
  rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.re_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hx hz

theorem affine_bound (ht : 0 < t) (u v : ℂ) (s : ℝ≥0) :
    weight t s * ‖u - ((s:ℝ):ℂ)*v‖ ≤ ‖u‖ + (1/t)*‖v‖ := by
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos t s).le).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (s:ℝ) from s.property),mul_add,←mul_assoc]
  refine add_le_add (mul_le_of_le_one_left (norm_nonneg _) (weight_le ht.le _))
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [mul_comm]
  exact decay ht

theorem integrable_tilt (ht : 0 < t) (κ : ℝ) (f g u v : R) :
    Integrable (fun s : ℝ≥0 => (weight t s:ℂ) * tilt κ s f g u v) μ := by
  let a := Complex.I * symp f g u v/2
  let b := (B (u-f) (u-f) + κ*B (v-g) (v-g))/2
  refine (integrable_const (‖a‖+(1/t)*‖b‖)).mono' ?_ (Eventually.of_forall fun s => ?_)
  · exact (show Continuous (fun s : ℝ≥0 => (weight t s:ℂ)*tilt κ s f g u v) by
      unfold tilt weight; fun_prop).aestronglyMeasurable
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _ _),
    show tilt κ s f g u v = a-((s:ℝ):ℂ)*b by dsimp [tilt,a,b]; ring]
  exact affine_bound ht _ _ _

theorem exp_deriv (z w : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => w*Complex.exp ((y:ℂ)*z))
      (w*z*Complex.exp ((x:ℂ)*z)) x := by
  convert (((hasDerivAt_id' x).ofReal_comp.mul_const z).cexp.const_mul w) using 1
  rw [Complex.ofReal_one]
  ring

theorem diff_bound {z : ℂ} (hz : z.re ≤ 0) (w : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖x⁻¹ • (w*Complex.exp ((x:ℂ)*z) - w)‖ ≤ ‖w*z‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=x)
    (fun t _ => (exp_deriv z w t).hasDerivWithinAt)
    (fun t h => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (exp_bound hz h.1))
    x ⟨hx.le,le_rfl⟩
  simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,sub_zero] at h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_le_iff₀ hx,mul_comm x]
  exact h

theorem damp_derivative (ht : 0 < t) (D : ℝ≥0 → ℂ) (hc : Continuous D)
    (hn : ∀ s, (D s).re ≤ 0) (hi : Integrable (fun s => (weight t s:ℂ)*D s) μ) :
    Tendsto (fun x : ℝ => x⁻¹ •
      ((∫ s : ℝ≥0, (weight t s:ℂ)*Complex.exp ((x:ℂ)*D s) ∂μ) -
        ∫ s : ℝ≥0, (weight t s:ℂ) ∂μ))
      (𝓝[>] 0) (𝓝 (∫ s : ℝ≥0, (weight t s:ℂ)*D s ∂μ)) := by
  let F (x : ℝ) (s : ℝ≥0) :=
    x⁻¹ • ((weight t s:ℂ)*Complex.exp ((x:ℂ)*D s) - (weight t s:ℂ))
  have H : Tendsto (fun x => ∫ s, F x s ∂μ) (𝓝[>] 0)
      (𝓝 (∫ s : ℝ≥0, (weight t s:ℂ)*D s ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖(weight t s:ℂ)*D s‖) (Eventually.of_forall fun x => ?_) ?_ hi.norm
      (Eventually.of_forall fun s => ?_)
    · exact (show Continuous (F x) by unfold F weight; fun_prop).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Eventually.of_forall fun s => diff_bound (hn s) _ hx
    · simpa only [F,zero_add,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one] using
        (exp_deriv (D s) (weight t s) 0).tendsto_slope_zero_right
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  have ha : Integrable (fun s : ℝ≥0 => (weight t s:ℂ)) μ := by
    refine (integrable_const (1:ℝ)).mono' (Complex.continuous_ofReal.comp (weight_cont t)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun s => by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos _ _)]
      exact weight_le ht.le _
  have hb : Integrable (fun s : ℝ≥0 => (weight t s:ℂ)*Complex.exp ((x:ℂ)*D s)) μ := by
    refine ha.mono ?_ (Eventually.of_forall fun s => ?_)
    · exact (show Continuous (fun s => (weight t s:ℂ)*Complex.exp ((x:ℂ)*D s)) by
        unfold weight; fun_prop).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (exp_bound (hn s) hx.le)
  unfold F
  rw [integral_smul,integral_sub hb ha]

#print axioms integrable_tilt
#print axioms damp_derivative
end ADM.Quantum.HalfFock.Oscillator.Mix
