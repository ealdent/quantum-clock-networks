import ModularTime.AreaGridRectangle
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Undo the Abel regularization on the open principal arc. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 1400000

variable {B t : ℝ}

theorem turn_offset (ht : t ∈ Ico (0:ℝ) π) :
    0 < 1+cos t ∧ sin t/(1+cos t) = tan (t/2) := by
  have hc := cos_pos_of_mem_Ioo (show t/2 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,pi_pos],by linarith [ht.2]⟩)
  have ha : 1+cos t = 2*cos (t/2)^2 := by
    have h := cos_two_mul (t/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith
  have hs : sin t = 2*sin (t/2)*cos (t/2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [ha,hs,tan_eq_sin_div_cos]
  constructor
  · positivity
  · field_simp

theorem turn_at_one (ht : t ∈ Ico (0:ℝ) π) : turn 1 t = 2*t := by
  rw [turn,one_mul,one_mul,(turn_offset ht).2,arctan_tan (by linarith [pi_pos,ht.1])
    (by linarith [ht.2])]
  ring

theorem turn_upper (hB : B ∈ Ico (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) π) :
    turn B t ≤ 2*t := by
  rcases ht.2.eq_or_lt with he|he
  · rw [he,turn,sin_pi,mul_zero,zero_div,arctan_zero,mul_zero]
    positivity
  have hn := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have ha : t ∈ Ico (0:ℝ) π := ⟨ht.1,he⟩
  rw [← turn_at_one ha,turn,turn,one_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply arctan_le_arctan
  apply (div_le_div_iff₀ (offset_pos hB _) (turn_offset ha).1).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hB.2.le) hn]

theorem turn_continuous (hB : B ∈ Ico (0:ℝ) 1) :
    Continuous (turn B) := by
  have hc : Continuous (fun x => B*sin x/(1+B*cos x)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun x => (offset_pos hB x).ne')
  exact continuous_const.mul (continuous_arctan.comp hc)

theorem integral_turn_bound (hB : B ∈ Ico (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) π) :
    integralLog B t ≤ t^2 := by
  have hc : Continuous (fun x : ℝ => 2*x) := by fun_prop
  have he : (∫ x in Ioc 0 t, 2*x) = t^2 := by
    rw [primitive (g := fun x => x^2) ht.1 (fun x _ => by
      simpa using hasDerivAt_pow 2 x) hc.continuousOn]
    simp
  rw [rectangle hB ht.1,← he]
  exact setIntegral_mono_on (turn_continuous hB |>.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    measurableSet_Ioc (fun x hx => turn_upper hB ⟨hx.1.le,hx.2.trans ht.2⟩)

theorem positive_radius : ∀ᶠ B in 𝓝[<] (1:ℝ), B ∈ Ioo (0:ℝ) 1 :=
  Ioo_mem_nhdsLT zero_lt_one

theorem turn_limit (ht : t ∈ Ico (0:ℝ) π) :
    Tendsto (fun B => integralLog B t) (𝓝[<] (1:ℝ)) (𝓝 (t^2)) := by
  have he : (∫ x in Ioc 0 t, 2*x) = t^2 := by
    rw [primitive (g := fun x => x^2) ht.1 (fun x _ => by
      simpa using hasDerivAt_pow 2 x) (by fun_prop)]
    simp
  rw [← he]
  refine Tendsto.congr' (f₁ := fun B => ∫ x in Ioc 0 t, turn B x) ?_ ?_
  · filter_upwards [positive_radius] with B hB
    exact (rectangle ⟨hB.1.le,hB.2⟩ ht.1).symm
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2*π)
  · filter_upwards [positive_radius] with B hB
    exact (turn_continuous ⟨hB.1.le,hB.2⟩).aestronglyMeasurable
  · filter_upwards with B
    filter_upwards with x
    rw [turn,norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have hh (z : ℝ) : |arctan z| < π/2 := abs_lt.mpr
      ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩
    linarith [hh (B*sin x/(1+B*cos x))]
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hu : x ∈ Ico (0:ℝ) π := ⟨hx.1.le,hx.2.trans_lt ht.2⟩
    have hd : 1+(1:ℝ)*cos x ≠ 0 := by rw [one_mul]; exact (turn_offset hu).1.ne'
    have hn : ContinuousAt (fun B => B*sin x/(1+B*cos x)) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hd
    have hc : ContinuousAt (fun B => turn B x) 1 :=
      continuousAt_const.mul (continuous_arctan.continuousAt.comp hn)
    rw [← turn_at_one hu]
    exact hc.continuousWithinAt

end ModularTime.Gowdy.HistoryReader.Grid
