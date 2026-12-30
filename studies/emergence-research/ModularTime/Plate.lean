import ModularTime.PriceExpectation

namespace ModularTime.Zoom
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
open MeasureTheory Orientation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : Ω → ℝ} {h : ℝ}

def read (k a b c d : ℝ) (z w : ℂ) := k + a*z.re + b*z.im + c*w.re + d*w.im

theorem take_re (m : Measurable Y) (s : ℝ) :
    (spec μ Y s).re = ∫ x, cos (s*Y x) ∂μ := by
  simpa only [spec,RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] using
    (integral_re (spec_ok μ m s)).symm

theorem pair_average (μ : Measure Ω) [IsProbabilityMeasure μ] (m : Measurable Y)
    (s a b : ℝ) : a*(spec μ Y s).re + b*(spec μ Y s).im =
      ∫ x, a*cos (s*Y x) + b*sin (s*Y x) ∂μ := by
  have l : Measurable (fun x => s*Y x) := by fun_prop
  have i : Integrable (fun x => cos (s*Y x)) μ := trig_ok l Prod.snd continuous_snd
  have j : Integrable (fun x => sin (s*Y x)) μ := trig_ok l Prod.fst continuous_fst
  rw [integral_add (i.const_mul _) (j.const_mul _),integral_const_mul,
    integral_const_mul,take_re m,imaginary μ m]

theorem chart (μ : Measure Ω) [IsProbabilityMeasure μ] (m : Measurable Y)
    (h k a b c d : ℝ) :
    read k a b c d (spec μ Y h) (spec μ Y (2*h)) =
    ∫ x, k + (a*cos (h*Y x)+b*sin (h*Y x)) +
      (c*cos (2*(h*Y x))+d*sin (2*(h*Y x))) ∂μ := by
  have ok (s a b : ℝ) : Integrable (fun x => a*cos (s*Y x)+b*sin (s*Y x)) μ :=
    trig_ok (Y := fun x => s*Y x) (by fun_prop) (fun z => a*z.2+b*z.1) (by fun_prop)
  have e : Integrable (fun x => k + (a*cos (h*Y x)+b*sin (h*Y x))) μ :=
    (integrable_const _).add (ok _ _ _)
  simp only [← mul_assoc (2:ℝ) h]
  rw [integral_add e (ok _ _ _),integral_add (integrable_const _) (ok _ _ _),
    ← pair_average μ m,← pair_average μ m,integral_const]
  simp [read]
  ring

def fourthRead := read 6 (-8) 0 2 0

def signedRead (b : ℝ) := read b 0 (-2-b^2) (-b) 1

def squareRead (b : ℝ) :=
  read (6+6*b^2+b^4) (-8-4*b^2) (-8*b-4*b^3) (2-2*b^2) (4*b)

theorem measure_four (m : Measurable Y) (h : ℝ) :
    fourthRead (spec μ Y h) (spec μ Y (2*h)) = ∫ x, chord (h*Y x)^2 ∂μ := by
  rw [fourthRead,chart μ m]
  apply integral_congr_ae
  filter_upwards with x
  rw [cos_two_mul,chord]
  ring

theorem measure_signed (m : Measurable Y) (h b : ℝ) :
    signedRead b (spec μ Y h) (spec μ Y (2*h)) =
      ∫ x, -sin (h*Y x) * weight b (h*Y x) ∂μ := by
  rw [signedRead,chart μ m]
  apply integral_congr_ae
  filter_upwards with x
  rw [sin_two_mul,cos_two_mul,weight,chord]
  linear_combination (-2*b) * sin_sq_add_cos_sq (h*Y x)

theorem measure_square (m : Measurable Y) (h b : ℝ) :
    squareRead b (spec μ Y h) (spec μ Y (2*h)) =
      ∫ x, weight b (h*Y x)^2 ∂μ := by
  rw [squareRead,chart μ m]
  apply integral_congr_ae
  filter_upwards with x
  rw [sin_two_mul,cos_two_mul,weight,chord]
  linear_combination (-4*b^2) * sin_sq_add_cos_sq (h*Y x)

theorem finite_energy (m : Measurable Y) (i : Integrable Y μ)
    (p : ∀ x, 0 ≤ Y x) (t : 0 ≤ h) (b : ℝ) :
    let z := spec μ Y h
    let w := spec μ Y (2*h)
    2*π * (max (signedRead b z w) 0)^4 ≤
      (h*(∫ x, Y x ∂μ)-z.im) * fourthRead z w * squareRead b z w ^ 2 := by
  dsimp only
  rw [measure_four m,measure_signed m,measure_square m,imaginary μ m]
  have e : h*(∫ x, Y x ∂μ) = ∫ x, h*Y x ∂μ := (integral_const_mul h Y).symm
  rw [e]
  exact certificate (Y := fun x => h*Y x) (by fun_prop) (i.const_mul h)
    (fun x => mul_nonneg t (p x)) b
end
end ModularTime.Zoom
