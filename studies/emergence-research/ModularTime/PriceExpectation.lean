import ModularTime.PriceCauchy

namespace ModularTime.Zoom
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
open MeasureTheory Set Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ}

theorem trig_ok (m : Measurable Y) (f : ℝ × ℝ → ℝ) (p : Continuous f) :
    Integrable (fun x => f (sin (Y x),cos (Y x))) μ := by
  have c : IsCompact ((Set.Icc (-1:ℝ) 1) ×ˢ (Set.Icc (-1:ℝ) 1)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨z,_,w⟩ := c.exists_isMaxOn ⟨(0,0),by norm_num⟩ p.norm.continuousOn
  apply Integrable.of_bound (by fun_prop) ‖f z‖
  exact Eventually.of_forall fun x => w (show (sin (Y x),cos (Y x)) ∈ _ from
    ⟨abs_le.mp (abs_sin_le_one _),abs_le.mp (abs_cos_le_one _)⟩)

/-- A finite-spacing certificate. No higher moments are assumed. -/
theorem certificate (m : Measurable Y) (i : Integrable Y μ)
    (h : ∀ x, 0 ≤ Y x) (b : ℝ) :
    2*π*(max (∫ x, -sin (Y x)*weight b (Y x) ∂μ) 0)^4 ≤
    ((∫ x, Y x ∂μ) - (∫ x, sin (Y x) ∂μ)) *
      (∫ x, chord (Y x)^2 ∂μ) * (∫ x, weight b (Y x)^2 ∂μ)^2 := by
  have j : Integrable (fun x => sin (Y x)) μ := trig_ok m Prod.fst continuous_fst
  have k : Integrable (fun x => Y x - sin (Y x)) μ := i.sub j
  have r : Integrable (fun x => chord (Y x)^2) μ :=
    trig_ok m (fun z => (2-2*z.2)^2) (by fun_prop)
  have u : Integrable (fun x => weight b (Y x)^2) μ :=
    trig_ok m (fun z => (2-2*z.2-2*b*z.1+b^2)^2) (by fun_prop)
  have v : Integrable (fun x => back (Y x)^2) μ :=
    trig_ok m (fun z => max (-z.1) 0 ^ 2) (by fun_prop)
  have e : Integrable (fun x => back (Y x)*weight b (Y x)) μ :=
    trig_ok m (fun z => max (-z.1) 0 * (2-2*z.2-2*b*z.1+b^2)) (by fun_prop)
  have l : Integrable (fun x => -sin (Y x)*weight b (Y x)) μ :=
    trig_ok m (fun z => -z.1 * (2-2*z.2-2*b*z.1+b^2)) (by fun_prop)
  have t := price_cs v k (r.div_const (2*π))
    (fun x => sub_nonneg.mpr (sin_le (h x))) (fun _ => by positivity)
    (fun x => loss_sq (h x))
  rw [integral_sub i j,integral_div] at t
  have w := price_cs e v u (fun x => sq_nonneg _) (fun x => sq_nonneg _)
    (fun x => le_of_eq (mul_pow _ _ 2))
  have a : max (∫ x, -sin (Y x)*weight b (Y x) ∂μ) 0 ≤
      ∫ x, back (Y x)*weight b (Y x) ∂μ :=
    max_le (integral_mono l e fun x => mul_le_mul_of_nonneg_right (le_max_left _ _)
      (weight_pos _ _)) (integral_nonneg fun x => mul_nonneg (le_max_right _ _) (weight_pos _ _))
  have q := (pow_le_pow_left₀ (le_max_right _ _) a 2).trans w
  have s := pow_le_pow_left₀ (sq_nonneg _) q 2
  rw [mul_pow,← pow_mul] at s
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at t
  have y := mul_le_mul_of_nonneg_right t (sq_nonneg (∫ x, weight b (Y x)^2 ∂μ))
  rw [show (2:ℕ)*2 = 4 by decide] at s
  refine le_trans ?_ y
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    (mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ 2*π))
end
end ModularTime.Zoom
