import ModularTime.AreaPhaseCosine

/-! A support inequality for the complex cross term of any two
preparations. The cross density can have norm strictly below one. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader
open Real MeasureTheory Set
set_option maxHeartbeats 1100000

def rotate (t : ℝ) := Complex.exp ((↑(-t) : ℂ)*Complex.I)

theorem rotate_norm (t : ℝ) : ‖rotate t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem rotate_re (t : ℝ) : (rotate t).re = cos t := by
  rw [rotate, Complex.exp_ofReal_mul_I_re,cos_neg]

theorem rotate_gap (p q t : ℝ) :
    ‖(p : ℂ)-q*rotate t‖^2 = p^2+q^2-2*p*q*cos t := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,Complex.norm_real,norm_mul,Complex.norm_real,rotate_norm]
  simp only [norm_eq_abs,mul_one,sq_abs,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,zero_mul,sub_zero,rotate_re]
  ring

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {f : α → ℝ} {g : α → ℂ} {a p q : ℝ}

theorem square_average {s : α → ℝ} (hs : Integrable s μ)
    (hs2 : Integrable (fun x => s x^2) μ) :
    (∫ x, s x ∂μ)^2 ≤ ∫ x, s x^2 ∂μ := by
  let m := ∫ x, s x ∂μ
  have h : (∫ x, 2*m*s x ∂μ) ≤ ∫ x, s x^2 + m^2 ∂μ :=
    integral_mono (hs.const_mul _) (hs2.add (integrable_const _))
      (fun x => by change 2*m*s x ≤ s x^2+m^2; nlinarith [sq_nonneg (m-s x)])
  rw [integral_const_mul,integral_add hs2 (integrable_const _),
    show (∫ _x : α, m^2 ∂μ) = m^2 by simp] at h
  unfold m at h
  linarith only [h]

theorem phase_integrable (hf : Measurable f) (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    Integrable (fun x => rotate (f x)*g x) μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono'
  · exact (show Measurable (fun x => rotate (f x)*g x) by unfold rotate; fun_prop).aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul,rotate_norm,one_mul]
    exact hb x

theorem phase_test (hf : Measurable f) (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hm : cos a ≤ ∫ x, cos (f x) ∂μ) :
    ‖(p:ℂ)*(∫ x, g x ∂μ) - q*(∫ x, rotate (f x)*g x ∂μ)‖^2 ≤
        p^2+q^2-2*p*q*cos a := by
  let c := fun x => (p:ℂ)-q*rotate (f x)
  have ig : Integrable g μ := (integrable_const (μ:=μ) (1:ℝ)).mono'
    hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have ic : Integrable c μ := by
    apply (integrable_const (μ:=μ) (p+q)).mono'
    · exact (show Measurable c by unfold c rotate; fun_prop).aestronglyMeasurable
    · filter_upwards with x
      exact (norm_sub_le _ _).trans (by
        rw [norm_mul,rotate_norm,mul_one,Complex.norm_real,Complex.norm_real,
          norm_eq_abs,norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg hq])
  have iz := phase_integrable (μ:=μ) hf hg hb
  have icg := (ig.const_mul (p:ℂ)).sub (iz.const_mul (q:ℂ))
  have he : (p:ℂ)*(∫ x, g x ∂μ) - q*(∫ x, rotate (f x)*g x ∂μ) =
      ∫ x, c x * g x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (ig.const_mul _) (iz.const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    unfold c
    ring
  have hn : ‖∫ x, c x*g x ∂μ‖ ≤ ∫ x, ‖c x‖ ∂μ := by
    apply (norm_integral_le_integral_norm _).trans
    have ie : Integrable (fun x => c x*g x) μ := by
      apply icg.congr
      filter_upwards with x
      simp only [c,Pi.sub_apply,sub_mul,mul_assoc]
    apply integral_mono ie.norm ic.norm
    intro x
    change ‖c x*g x‖ ≤ ‖c x‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb x)
  have i0 : Integrable (fun x => cos (f x)) μ :=
    (integrable_const (μ:=μ) (1:ℝ)).mono'
      (continuous_cos.measurable.comp hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [norm_eq_abs]; exact abs_cos_le_one _)
  have h2 : (fun x => ‖c x‖^2) = fun x => p^2+q^2-2*p*q*cos (f x) :=
    funext fun x => rotate_gap _ _ _
  have i2 : Integrable (fun x => ‖c x‖^2) μ := by
    rw [h2]
    exact (integrable_const _).sub (i0.const_mul _)
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  apply (square_average ic.norm i2).trans
  change (∫ x, ‖c x‖^2 ∂μ) ≤ _
  rw [show (∫ x, ‖c x‖^2 ∂μ) = ∫ x, p^2+q^2-2*p*q*cos (f x) ∂μ by rw [h2],
      integral_sub (integrable_const _) (i0.const_mul _),integral_const_mul,
      show (∫ _x : α, p^2+q^2 ∂μ) = p^2+q^2 by simp]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hm (by positivity)) _

end ModularTime.Gowdy.HistoryReader
