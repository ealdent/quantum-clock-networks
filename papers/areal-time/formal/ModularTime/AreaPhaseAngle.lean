import ModularTime.AreaPhaseTest

/-! The sharp angular change of a complex mean under a random phase.
We avoid dividing by a vanishing sine or cosine at either endpoint. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader
open Real MeasureTheory Set
set_option maxHeartbeats 1150000

private theorem trig_gap (a t : ℝ) :
    cos (t-a)^2 + cos t^2 - 2*cos (t-a)*cos t*cos a = sin a^2 := by
  rw [cos_sub]
  linear_combination (sin a)^2 * sin_sq_add_cos_sq t - (cos t)^2 * sin_sq_add_cos_sq a

private theorem sine_gap (a t : ℝ) :
    cos (t-a)*sin t - cos t*sin (t-a) = sin a := by
  rw [sin_sub,cos_sub]
  linear_combination sin a * sin_sq_add_cos_sq t

variable {a : ℝ} {u v : ℂ}

theorem angle_test (ha : 0 ≤ a) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (test : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        ‖(p:ℂ)*u - (q:ℂ)*v‖^2 ≤ p^2+q^2-2*p*q*cos a) :
    arcsin ‖u‖ ≤ arcsin ‖v‖ + a := by
  by_contra! h
  obtain ⟨t,ht,htu⟩ := exists_between h
  have h0 := arcsin_nonneg.mpr (norm_nonneg v)
  have ht0 : 0 < t := (add_nonneg h0 ha).trans_lt ht
  have ht1 := htu.trans_le (arcsin_le_pi_div_two _)
  have hp : 0 < cos (t-a) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  have hq : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],ht1⟩
  have h1 : sin t < ‖u‖ := by
    rw [← sin_arcsin ((show (-1:ℝ) ≤ 0 by norm_num).trans (norm_nonneg u)) hu]
    exact strictMonoOn_sin ⟨by linarith [pi_pos],ht1.le⟩
      ⟨neg_pi_div_two_le_arcsin _,arcsin_le_pi_div_two _⟩ htu
  have h2 : ‖v‖ < sin (t-a) := by
    rw [← sin_arcsin ((show (-1:ℝ) ≤ 0 by norm_num).trans (norm_nonneg v)) hv]
    exact strictMonoOn_sin ⟨neg_pi_div_two_le_arcsin _,arcsin_le_pi_div_two _⟩
      ⟨by linarith [pi_pos],by linarith⟩ (by linarith)
  have hs := test _ _ hp.le hq.le
  rw [trig_gap] at hs
  have hn := le_of_sq_le_sq hs (sin_nonneg_of_nonneg_of_le_pi ha (by linarith [pi_pos]))
  have hb := (norm_sub_norm_le ((cos (t-a):ℂ)*u) ((cos t:ℂ)*v)).trans hn
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_eq_abs,norm_eq_abs,
    abs_of_pos hp,abs_of_pos hq] at hb
  linarith only [hb,sine_gap a t,mul_lt_mul_of_pos_left h1 hp,mul_lt_mul_of_pos_left h2 hq]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {f : α → ℝ} {g : α → ℂ}

theorem mean_norm_le_one (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    ‖∫ x, g x ∂μ‖ ≤ 1 := by
  have h : Integrable g μ := (integrable_const (μ:=μ) (1:ℝ)).mono'
    hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  apply (norm_integral_le_integral_norm _).trans
  simpa using integral_mono h.norm (integrable_const (1:ℝ)) hb

theorem phase_angle (hf : Measurable f) (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1)
    (h2 : Integrable (fun x => f x^2) μ) (ha : 0 ≤ a) (he : (∫ x, f x^2 ∂μ) ≤ a^2) :
    arcsin ‖∫ x, g x ∂μ‖ ≤ arcsin ‖∫ x, rotate (f x)*g x ∂μ‖ + a := by
  rcases le_total a π with h | h
  · have hc : Integrable (fun x => cos (f x)) μ :=
      (integrable_const (μ:=μ) (1:ℝ)).mono'
        (continuous_cos.measurable.comp hf).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by rw [norm_eq_abs]; exact abs_cos_le_one _)
    have hm := mean_cosine ⟨ha,h⟩ h2 hc he
    refine angle_test ha (mean_norm_le_one hg hb) (mean_norm_le_one ?_ ?_)
      (fun _ _ hp hq => phase_test hf hg hb hp hq hm)
    · unfold rotate
      fun_prop
    · intro x
      rw [norm_mul,rotate_norm,one_mul]
      exact hb x
  exact (arcsin_le_pi_div_two _).trans
    (le_add_of_nonneg_of_le (arcsin_nonneg.mpr (norm_nonneg _)) (by linarith [pi_pos]))

end ModularTime.Gowdy.HistoryReader
