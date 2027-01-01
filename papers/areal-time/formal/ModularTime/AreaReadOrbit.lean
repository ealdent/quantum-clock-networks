import ModularTime.AreaReadBlur

/-! If every mark starts from the same transported vector, the
measured spectrum is exactly a convolution with the Fejér density. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Read
open Real MeasureTheory Set Finset
set_option maxHeartbeats 1350000

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {f : α → ℝ} {v : Fin n → Fin n → E}

def OrbitGram (μ : Measure α) (f : α → ℝ) (v : Fin n → Fin n → E) :=
  ∀ j k, (n:ℂ) * gram v j k = ∫ x, harmonic (-delta j k) (f x) ∂μ

theorem OrbitGram.mass (h : OrbitGram μ f v) :
    (∫ t, spectrum v t ∂circle) = 1 := by
  rw [spectrum_mean]
  have hd (j : Fin n) : (∑ i, ‖v i j‖^2) = 1/(n:ℝ) := by
    have hp : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    rw [eq_div_iff hp,mul_comm]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_one,Complex.ofReal_natCast]
    have hx := h j j
    simpa only [gram,square_self,(delta_zero j j).mpr rfl,neg_zero,harmonic_zero,
      integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using hx
  simp only [hd,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

theorem frequency_int (hf : Measurable f) (k : ℤ) :
    Integrable (fun x => harmonic k (f x)) μ := by
  apply Integrable.of_bound ((harmonic_cont k).measurable.comp hf).aestronglyMeasurable 1
  filter_upwards with x
  exact (rotate_norm _).le

omit [NeZero n] in
theorem OrbitGram.convolution (h : OrbitGram μ f v) (hf : Measurable f) (t : ℝ) :
    n * spectrum v t = ∫ x, fejer n (t-f x) ∂μ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,spectrum_eq,← integral_complex_ofReal]
  simp_rw [fejer_character,harmonic_sub]
  have hi (j k : Fin n) : Integrable (fun x => harmonic (delta j k) t *
      harmonic (-delta j k) (f x)) μ := (frequency_int hf _).const_mul _
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun k _ => hi j k),
    mul_sum]
  apply sum_congr rfl
  intro j _
  rw [integral_finset_sum _ (fun k _ => hi j k),mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_left_comm,h j k,integral_const_mul]

theorem convolution_int (n : ℕ) (hf : Measurable f) :
    Integrable (Function.uncurry (fun t x => t^2 * fejer n (t-f x))) (circle.prod μ) := by
  have hm : Measurable (Function.uncurry (fun t x => t^2 * fejer n (t-f x))) :=
    (measurable_fst.pow_const _).mul ((fejer_cont n).measurable.comp
      (measurable_fst.sub (hf.comp measurable_snd)))
  apply Integrable.of_bound hm.aestronglyMeasurable (π^2*(n:ℝ)^2)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae circle_support] with p hp
  have ha := abs_le.mpr ⟨hp.1.le,hp.2⟩
  have hb := fejer_bound n (p.1-f p.2)
  rw [norm_eq_abs,Function.uncurry_apply_pair]
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hb.1)]
  exact mul_le_mul (sq_le_sq.mpr (ha.trans (le_abs_self _))) hb.2 hb.1 (sq_nonneg _)

theorem OrbitGram.second (h : OrbitGram μ f v) (hf : Measurable f)
    (hi : Integrable (fun x => f x ^ 2) μ) :
    (∫ t, t^2 * spectrum v t ∂circle) ≤ (∫ x, f x^2 ∂μ) + π^2/(2*n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hj := convolution_int (μ := μ) n hf
  apply le_of_mul_le_mul_left _ hn
  rw [← integral_const_mul]
  simp_rw [mul_left_comm (n:ℝ) (_^2),h.convolution hf,← integral_const_mul]
  rw [integral_integral_swap hj]
  have hk : Integrable (fun x => n * f x^2 + π^2/2) μ :=
    (hi.const_mul _).add (integrable_const _)
  refine (integral_mono hj.integral_prod_right hk (fun x => shifted_second n (f x))).trans ?_
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  field_simp
  linarith

end ModularTime.Gowdy.HistoryReader.Read
