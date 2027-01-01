import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import ModularTime.AreaLeakReflection

/-! Gaussian limit after scaling the interior frequency by the square root
of the time-bandwidth product. The domination holds on the whole real line. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Leakage
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def point (r x : ℝ) := √(1-(x/r)^2)

def shape (r x : ℝ) := exp (-2*x^2/(1+point r x))

theorem point_le (r x : ℝ) : point r x ≤ 1 :=
  sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))

theorem shape_le (r x : ℝ) : shape r x ≤ exp (-x^2) := by
  have h := mul_le_mul_of_nonneg_left (point_le r x) (sq_nonneg x)
  have hp : 0 ≤ point r x := sqrt_nonneg _
  rw [shape,exp_le_exp,div_le_iff₀ (by positivity)]
  linarith only [h]

theorem shape_exact {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ r) :
    shape r x = exp (2*r^2*(point r x-1)) := by
  have hy : (x/r)^2 ≤ 1 := by
    rw [div_pow,div_le_one (by positivity),← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hx _
  have hh : point r x ^ 2=1-(x/r)^2 := sq_sqrt (sub_nonneg.mpr hy)
  have hp : 0 ≤ point r x := sqrt_nonneg _
  unfold shape
  congr 1
  rw [div_eq_iff (by positivity)]
  rw [div_pow,eq_sub_iff_add_eq,← eq_sub_iff_add_eq',div_eq_iff (by positivity)] at hh
  linarith only [hh]

theorem point_limit {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (x : ℝ) :
    Tendsto (fun n => point (r n) x) atTop (𝓝 1) := by
  simpa [point] using ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((hr.const_div_atTop x).pow 2)).sqrt

theorem shape_limit {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (x : ℝ) :
    Tendsto (fun n => shape (r n) x) atTop (𝓝 (exp (-x^2))) := by
  have h := (tendsto_const_nhds (x := -2*x^2)).div
    ((point_limit hr x).const_add 1) (by norm_num)
  rw [show -2*x^2/(1+1)= -x^2 by ring] at h
  exact (continuous_exp.tendsto _).comp h

end ModularTime.Gowdy.HistoryReader.Leakage
