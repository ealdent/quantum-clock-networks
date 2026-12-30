import ModularTime.LagMean

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace


variable {f g : ℝ → ℝ}

theorem w_int (h : Continuous f) : Integrable (fun u => weight u * f u) draw :=
  (show Continuous (fun u => weight u * f u) by unfold weight; fun_prop).integrableOn_Ioc

theorem avg_add (u : Continuous f) (v : Continuous g) :
    avg (fun t => f t + g t) = avg f + avg g := by
  simp only [avg,mul_add]
  exact integral_add (w_int u) (w_int v)

theorem avg_sub (u : Continuous f) (v : Continuous g) :
    avg (fun t => f t - g t) = avg f - avg g := by
  simp only [avg,mul_sub]
  exact integral_sub (w_int u) (w_int v)

theorem avg_mul (c : ℝ) (f : ℝ → ℝ) : avg (fun t => c * f t) = c * avg f := by
  unfold avg
  simp_rw [mul_left_comm (weight _) c]
  exact integral_const_mul _ _

theorem avg_nonneg (h : ∀ u, 0 ≤ f u) : 0 ≤ avg f := by
  apply integral_nonneg_of_ae
  filter_upwards [weight_nonneg] with u hu
  exact mul_nonneg hu (h _)

theorem avg_le (u : Continuous f) (v : Continuous g)
    (h : ∀ t, f t ≤ g t) : avg f ≤ avg g := by
  apply integral_mono_ae (w_int u) (w_int v)
  filter_upwards [weight_nonneg] with t ht
  exact mul_le_mul_of_nonneg_left (h t) ht

theorem avg_square (u : Continuous f) : (avg f)^2 ≤ avg (fun t => f t ^ 2) := by
  have k := avg_nonneg (f := fun t => f t^2 - 2*avg f*f t + avg f^2)
    (fun t => by nlinarith [sq_nonneg (f t - avg f)])
  rw [avg_add (by fun_prop) (by fun_prop),avg_sub (by fun_prop) (by fun_prop),
    avg_mul,avg_const] at k
  linarith


end ModularTime.SpectrumTest

