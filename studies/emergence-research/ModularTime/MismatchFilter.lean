import ModularTime.LagKernel

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace


variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- Use the positive measure of the centered vector v-pg. It may retain
mass at zero if the preparation energy is degenerate. -/
def even (μ : Measure ℝ) (p t : ℝ) := p^2 + ∫ x, cos (x*t) ∂μ

def mismatches (d : ℝ → ℝ) :=
  avg (fun t => avg (fun s => (d (t+s)-d |t-s|)/4)) / top^2

def captured (μ : Measure ℝ) := ∫ x, gain x ^ 2 ∂μ

theorem integrable_cos (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x => cos (x*t)) μ := by
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
  exact Eventually.of_forall (fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

theorem even_abs (μ : Measure ℝ) (p t : ℝ) : even μ p |t| = even μ p t := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
  simp [abs_of_nonpos ht,even]

theorem sine_product {p : ℝ} {d : ℝ → ℝ} (e : ∀ t, d t = 2*p-2*even μ p t) (t s : ℝ) :
    (d (t+s)-d |t-s|)/4 = ∫ x, sin (x*t)*sin (x*s) ∂μ := by
  rw [e,e,even_abs,even,even]
  have z (x : ℝ) : sin (x*t)*sin (x*s) =
      (2:ℝ)⁻¹ * (cos (x*(t-s)) - cos (x*(t+s))) := by
    rw [mul_sub x t s,mul_add x t s,cos_sub,cos_add]
    ring
  simp_rw [z]
  rw [integral_const_mul,integral_sub (integrable_cos _ _) (integrable_cos _ _)]
  ring

theorem norm_sin (x : ℝ) : ‖sin x‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_sin_le_one _

theorem inner_avg (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    avg (fun s => ∫ x, sin (x*t)*sin (x*s) ∂μ) =
      ∫ x, sine x * sin (x*t) ∂μ := by
  rw [avg_swap (fun s x => sin (x*t)*sin (x*s)) (by unfold Function.uncurry; fun_prop)
    (fun _ _ => by rw [norm_mul]; exact mul_le_one₀ (norm_sin _) (norm_nonneg _) (norm_sin _))]
  simp_rw [avg_mul,avg_sin]
  exact integral_congr_ae (Eventually.of_forall (fun _ => mul_comm _ _))

/-- Two independently randomized lags reveal the unsigned spectral score
through just the two classical mismatch rates. -/
theorem capture {p : ℝ} {d : ℝ → ℝ} (e : ∀ t, d t = 2*p-2*even μ p t) :
    mismatches d = captured μ := by
  unfold mismatches
  simp_rw [sine_product e,inner_avg]
  rw [avg_swap (fun t x => sine x * sin (x*t)) (by
    unfold Function.uncurry
    exact (csine.comp continuous_snd).mul (by fun_prop))
    (fun _ _ => by rw [norm_mul]; exact mul_le_one₀ (sine_norm _) (norm_nonneg _) (norm_sin _))]
  simp_rw [avg_mul,avg_sin]
  unfold captured
  rw [← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [gain,div_pow,sq (sine x)]


end ModularTime.SpectrumTest

