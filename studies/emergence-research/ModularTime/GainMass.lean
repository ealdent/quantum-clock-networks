import ModularTime.MismatchFilter

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace


variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem gain_sq (x : ℝ) : gain x^2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (gain_abs _)

theorem gain_int (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable gain μ :=
  Integrable.of_bound cgain.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact gain_abs x)

theorem gain2_int (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun x => gain x^2) μ :=
  Integrable.of_bound (cgain.pow 2).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [norm_of_nonneg (sq_nonneg _)]; exact gain_sq x)

theorem captured_pos (μ : Measure ℝ) : 0 ≤ captured μ :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem captured_le (μ : Measure ℝ) [IsFiniteMeasure μ] :
    captured μ ≤ μ.real univ := by
  have d := integral_mono (gain2_int μ) (integrable_const (1:ℝ))
    (show (fun x => gain x^2) ≤ fun _ => 1 from gain_sq)
  simpa [captured,integral_const] using d

theorem capture_exact : captured μ = μ.real univ ↔ ∀ᵐ x ∂μ, |x| = π := by
  have f : Integrable (fun x => 1-gain x^2) μ :=
    (integrable_const _).sub (gain2_int μ)
  have pos : 0 ≤ fun x => 1-gain x^2 := fun x => sub_nonneg.mpr (gain_sq x)
  have d := integral_eq_zero_iff_of_nonneg pos f
  rw [integral_sub (integrable_const _) (gain2_int μ),integral_const,smul_eq_mul,
    mul_one,sub_eq_zero,eq_comm] at d
  rw [captured,d]
  apply eventually_congr
  exact Eventually.of_forall fun x => by
    change 1-gain x^2 = 0 ↔ _
    rw [sub_eq_zero,eq_comm,gain_eq]

theorem mass_ineq (μ : Measure ℝ) [IsFiniteMeasure μ] {s : Set ℝ} (ms : MeasurableSet s)
    (r : ℝ) (d : |r| = 1) (h : ∀ x ∉ s, 0 ≤ r*gain x) :
    captured μ ≤ r*(∫ x, gain x ∂μ) + 2*μ.real s := by
  have u := (gain_int μ).const_mul r
  have v : Integrable (fun a => 2*s.indicator (1 : ℝ → ℝ) a) μ := ((integrable_const (μ := μ) (1:ℝ)).indicator ms).const_mul (2:ℝ)
  rw [← integral_indicator_one ms,← integral_const_mul,← integral_const_mul]
  rw [← integral_add u v]
  refine integral_mono (gain2_int μ) (u.add v) ?_
  intro x
  have e : |r*gain x| ≤ 1 := by rw [abs_mul,d,one_mul]; exact gain_abs x
  have l : (r*gain x)^2 = gain x^2 := by rw [mul_pow,← sq_abs r,d,one_pow,one_mul]
  change gain x ^ 2 ≤ r * gain x + 2 * s.indicator 1 x
  by_cases a : x ∈ s
  · rw [indicator_of_mem a,Pi.one_apply]
    linarith [(abs_le.mp e).1, gain_sq x]
  rw [indicator_of_notMem a,mul_zero,add_zero,← l,sq]
  exact mul_le_of_le_one_right (h _ a) (abs_le.mp e).2

def positive (μ : Measure ℝ) := μ.real (Ioi 0)
def negative (μ : Measure ℝ) := μ.real (Iio 0)

theorem left_mass (μ : Measure ℝ) [IsFiniteMeasure μ] :
    captured μ ≤ (∫ x, gain x ∂μ) + 2*negative μ := by
  simpa only [negative,one_mul] using mass_ineq μ (measurableSet_Iio (a := (0:ℝ))) 1
    (by norm_num) (fun x h => by
      rw [one_mul]; exact div_nonneg (sine_nonneg (not_lt.mp h)) top_pos.le)

theorem right_mass (μ : Measure ℝ) [IsFiniteMeasure μ] :
    captured μ ≤ -(∫ x, gain x ∂μ) + 2*positive μ := by
  have e : ∀ x ∉ Ioi (0:ℝ), 0 ≤ -1*gain x := by
    intro x h
    have c := sine_nonneg (neg_nonneg.mpr (show x ≤ 0 from not_lt.mp h))
    rw [sine_odd] at c
    rw [neg_one_mul,gain,← neg_div]
    exact div_nonneg c top_pos.le
  simpa only [positive,neg_one_mul] using mass_ineq μ measurableSet_Ioi (-1) (by norm_num) e


end ModularTime.SpectrumTest

