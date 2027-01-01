import TorusSharpPeakLimits

/-! # Automatic Lipschitz continuity of the Gaussian coordinate multiplier -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set MeasureTheory
open scoped Topology NNReal Real
set_option maxHeartbeats 640000

variable {f : ℝ → ℝ} {C s t : ℝ}

/-- Recenter the Gaussian and its left half-line by the same amount. -/
private theorem kernel_left (t b : ℝ) :
    (∫ x in Iic b, kernel x t) = ∫ x in Iic (b-t/2), kernel x 0 := by
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iic,
    ← integral_add_right_eq_self _ (t/2)]
  apply integral_congr_ae
  filter_upwards with x
  have h : x+t/2 ∈ Iic b ↔ x ∈ Iic (b-t/2) := by
    simp only [mem_Iic,le_sub_iff_add_le]
  by_cases hx : x ∈ Iic (b-t/2)
  · rw [indicator_of_mem (h.mpr hx),indicator_of_mem hx]
    simp only [kernel,add_sub_cancel_right,zero_div,sub_zero]
  rw [indicator_of_notMem (mt h.mp hx),indicator_of_notMem hx]

private theorem kernel_sign (s t x : ℝ) (h : 0 ≤ (t-s)*(s+t-4*x)) :
    kernel x t ≤ kernel x s := by
  unfold kernel
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith only [h]

/-- Exact L¹ distance. The two Gaussians switch order at the midpoint
of their centers, and their total masses agree. -/
theorem kernel_distance (hst : s ≤ t) :
    (∫ x : ℝ, |kernel x s - kernel x t|) =
      2 * ∫ x in (s-t)/4..(t-s)/4, kernel x 0 := by
  let b := (s+t)/4
  let h (x : ℝ) := kernel x s - kernel x t
  have hi : Integrable h := (Peak.integrable s).sub (Peak.integrable t)
  have hz : (∫ x, h x) = 0 := by
    unfold h
    rw [integral_sub (Peak.integrable s) (Peak.integrable t),kernel_integral,kernel_integral,sub_self]
  have he (x : ℝ) : |h x| = 2 * (Iic b).indicator h x - h x := by
    by_cases hx : x ∈ Iic b
    · have hle : 0 ≤ s+t-4*x := by change x ≤ (s+t)/4 at hx; linarith
      have hn : 0 ≤ h x := sub_nonneg.mpr
        (kernel_sign s t x (mul_nonneg (sub_nonneg.mpr hst) hle))
      rw [abs_of_nonneg hn,indicator_of_mem hx]
      ring
    have hge : t+s-4*x ≤ 0 := by change ¬x ≤ (s+t)/4 at hx; linarith
    have hn : h x ≤ 0 := sub_nonpos.mpr
      (kernel_sign t s x (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hst) hge))
    rw [abs_of_nonpos hn,indicator_of_notMem hx,mul_zero,zero_sub]
  change (∫ x : ℝ, |h x|) = _
  simp_rw [he]
  rw [integral_sub ((hi.indicator measurableSet_Iic).const_mul 2) hi,hz,sub_zero,
    integral_const_mul,integral_indicator measurableSet_Iic]
  unfold h
  rw [integral_sub (Peak.integrable s).integrableOn (Peak.integrable t).integrableOn,
    kernel_left s b,kernel_left t b,
    intervalIntegral.integral_Iic_sub_Iic (Peak.integrable 0).integrableOn
      (Peak.integrable 0).integrableOn,
    show b-t/2 = (s-t)/4 by dsimp [b]; ring,
    show b-s/2 = (t-s)/4 by dsimp [b]; ring]

theorem kernel_distance_le (s t : ℝ) :
    (∫ x : ℝ, |kernel x s - kernel x t|) ≤ Real.sqrt (2/π) * |s-t| := by
  wlog hst : s ≤ t generalizing s t
  · simp_rw [abs_sub_comm (kernel _ s) (kernel _ t),abs_sub_comm s t]
    exact this t s (le_of_not_ge hst)
  rw [kernel_distance hst,abs_of_nonpos (sub_nonpos.mpr hst)]
  have hb : (s-t)/4 ≤ (t-s)/4 := by linarith
  have hm : (∫ x in (s-t)/4..(t-s)/4, kernel x 0) ≤
      ∫ _ : ℝ in (s-t)/4..(t-s)/4, Real.sqrt (2/π) := by
    refine intervalIntegral.integral_mono hb (Peak.integrable 0).intervalIntegrable
      intervalIntegrable_const ?_
    intro x
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

/-- Only the amplitude of f enters the Lipschitz bound. -/
theorem smear_regular_bound (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) (s t : ℝ) :
    |smear f s - smear f t| ≤ (C * Real.sqrt (2/π)) * |s-t| := by
  have hi : Integrable (fun x => |kernel x s - kernel x t|) :=
    ((Peak.integrable s).sub (Peak.integrable t)).abs
  rw [smear,smear,← integral_sub (Peak.weighted hf hC s) (Peak.weighted hf hC t),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul C) ?_).trans ?_
  · refine ae_of_all _ fun x => ?_
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (kernel_distance_le s t) ((abs_nonneg _).trans (hC 0))

theorem smear_regular (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) :
    ∃ K : ℝ≥0, LipschitzWith K (smear f) := by
  have hc := (abs_nonneg _).trans (hC 0)
  refine ⟨⟨C * Real.sqrt (2/π),by positivity⟩,LipschitzWith.of_dist_le_mul fun s t => ?_⟩
  rw [Real.dist_eq,Real.dist_eq]
  exact smear_regular_bound hf hC s t

#print axioms kernel_distance
#print axioms kernel_distance_le
#print axioms smear_regular_bound
#print axioms smear_regular
end ADM.Quantum.Sharp
