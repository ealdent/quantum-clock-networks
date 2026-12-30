import ModularTime.LagLinear
import ModularTime.SinePeak

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace


variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem avg_swap (f : ℝ → ℝ → ℝ)
    (c : Continuous (Function.uncurry f)) (d : ∀ u x, ‖f u x‖ ≤ 1) :
    avg (fun u => ∫ x, f u x ∂μ) = ∫ x, avg (fun u => f u x) ∂μ := by
  unfold avg
  simp_rw [← integral_const_mul]
  apply integral_integral_swap
  refine Integrable.of_bound ?_ 2 ?_
  · apply Continuous.aestronglyMeasurable
    exact (show Continuous (fun z : ℝ × ℝ => weight z.1) by unfold weight; fun_prop).mul c
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae weight_bound] with z hz
  change ‖weight z.1 * f z.1 z.2‖ ≤ 2
  rw [norm_mul]
  exact (mul_le_mul hz (d _ _) (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)

theorem sine_norm (x : ℝ) : ‖sine x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_sine]
  have a := gain_abs |x|
  rw [gain,abs_div,abs_of_nonneg (sine_nonneg (abs_nonneg x)),abs_of_pos top_pos,
    div_le_one top_pos] at a
  exact a.trans ((div_le_one pi_pos).mpr (by linarith [pi_gt_three]))

theorem csine : Continuous sine := by
  have d : sine = fun x => ∫ t, weight t * sin (x*t) ∂draw :=
    funext (fun x => (avg_sin x).symm)
  rw [d]
  refine continuous_of_dominated (bound := fun _ => 2)
    (fun _ => Continuous.aestronglyMeasurable ?_) ?_ (integrable_const _)
    (Eventually.of_forall (fun _ => ?_))
  · unfold weight
    fun_prop
  · intro x
    filter_upwards [weight_bound] with y hy
    rw [norm_mul,Real.norm_eq_abs (sin _)]
    exact (mul_le_mul hy (abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  fun_prop

theorem cgain : Continuous gain := csine.div_const top

def odd (μ : Measure ℝ) (t : ℝ) := ∫ x, sin (x*t) ∂μ

theorem odd_cont : Continuous (odd μ) := by
  unfold odd
  exact continuous_of_dominated (bound := fun _ => 1)
    (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (fun _ => Eventually.of_forall (fun _ => by rw [Real.norm_eq_abs]; exact abs_sin_le_one _))
    (integrable_const _) (Eventually.of_forall (fun _ => by fun_prop))

theorem odd_avg (μ : Measure ℝ) [IsFiniteMeasure μ] :
    avg (odd μ) = top * ∫ x, gain x ∂μ := by
  unfold odd
  rw [avg_swap (fun t x => sin (x*t)) (by unfold Function.uncurry; fun_prop)
    (fun t x => by rw [Real.norm_eq_abs]; exact abs_sin_le_one _)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [avg_sin,gain,← mul_div_assoc,mul_comm, mul_div_cancel_right₀ _ top_pos.ne']


end ModularTime.SpectrumTest

