import ModularTime.AreaOrbitKernel

/-! Conditional variance for a dilation eigenvalue d and the induced
absolute error for an arctangent score at an arbitrary batch scale. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Set MeasureTheory Filter
set_option maxHeartbeats 1350000

def centered (n : ℕ) (d q t : ℝ) :=
  second n d t - (2*q)*first n d t + q^2*base n d t

theorem variance (n : ℕ) (d q : ℝ) (hq : (n+2:ℝ)*q = d) :
    (n+1:ℝ)*total (centered n d q) = (1+q^2)*total (base n d) := by
  have h0 : Continuous (base n d) := by unfold base; fun_prop
  have h1 : Continuous (first n d) := by unfold first; fun_prop
  have h2 : Continuous (second n d) := by unfold second; fun_prop
  obtain ⟨h,h'⟩ := kernel_moments n d
  have h3 : total (first n d) = q*total (base n d) := by
    apply mul_left_cancel₀ (show (n+2:ℝ) ≠ 0 by positivity)
    rw [h,← mul_assoc,hq]
  have he : total (centered n d q) =
      total (second n d) - (2*q)*total (first n d) + q^2*total (base n d) := by
    unfold total centered
    rw [intervalIntegral.integral_add ((h2.intervalIntegrable _ _).sub
      ((h1.intervalIntegrable _ _).const_mul _)) ((h0.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_sub (h2.intervalIntegrable _ _) ((h1.intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rw [he,h3,← hq]
  rw [h3,← hq] at h'
  linarith only [h']

theorem centered_eq (n : ℕ) (d q t : ℝ) (ht : 0 < cos t) :
    centered n d q t = (tan t - q)^2 * base n d t := by
  unfold centered base first second
  rw [tan_eq_sin_div_cos,pow_add,pow_succ]
  field_simp
  ring

theorem angular_noise (n : ℕ) (d q b : ℝ) (hq : (n+2:ℝ)*q = d) (hb : 1 ≤ b) :
    total (fun t => (arctan (b*tan t)-arctan (b*q))^2 * base n d t) ≤
      65*b^2/(n+1)*total (base n d) := by
  let C := 65*b^2/(1+q^2)
  have h1 : Continuous (fun t => C * centered n d q t) := by
    unfold centered base first second
    fun_prop
  have h2 : total (fun t => C * centered n d q t) =
      65*b^2/(n+1)*total (base n d) := by
    unfold total
    rw [intervalIntegral.integral_const_mul]
    change C*total (centered n d q) = _
    have ht := variance n d q hq
    have hm : 0 < 1+q^2 := by positivity
    unfold C
    field_simp
    unfold total at *
    linarith only [ht]
  rw [← h2]
  have hp : -(π/2) ≤ π/2 := by linarith only [pi_pos]
  unfold total
  rw [intervalIntegral.integral_of_le hp, intervalIntegral.integral_of_le hp]
  have halmost : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ π/2 := by
    rw [ae_iff]
    simp
  have hy : ∀ᵐ t ∂volume.restrict (Ioc (-(π/2)) (π/2)), 0 < cos t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc,
      ae_restrict_of_ae halmost] with t ht hne
    exact cos_pos_of_mem_Ioo ⟨ht.1,ht.2.lt_of_ne hne⟩
  refine integral_mono_of_nonneg ?_ (h1.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  · filter_upwards [hy] with t ht
    simp only [Pi.zero_apply]
    unfold base
    positivity
  filter_upwards [hy] with t ht
  rw [centered_eq n d q t ht,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold base; positivity)
  unfold C
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact smooth_relative hb _ _

end ModularTime.Gowdy.Typical
