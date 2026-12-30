import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace


/-- Sine response for the absolute difference of two independent U[0,1] draws. -/
def sine (x : ℝ) := 2 * (x - sin x) / x^2
def top := 2 / π
def gain (x : ℝ) := sine x / top
def shape (x : ℝ) := 2 * sin (x/2) - x * cos (x/2)

theorem shape_slope (x : ℝ) :
    HasDerivAt shape (x/2 * sin (x/2)) x := by
  unfold shape
  have h := (hasDerivAt_id' x).div_const (2:ℝ)
  convert (h.sin.const_mul 2).sub ((hasDerivAt_id' x).mul h.cos) using 1
  ring

theorem shape_pos {x : ℝ} (u : 0 < x) (v : x ≤ 2*π) : 0 < shape x := by
  have d : StrictMonoOn shape (Icc 0 (2*π)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr (fun a => (shape_slope a).continuousAt)).continuousOn ?_
    intro y h
    rw [interior_Icc] at h
    rw [(shape_slope y).deriv]
    exact mul_pos (by linarith [h.1])
      (sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2]))
  have j := d (left_mem_Icc.mpr (u.le.trans v)) ⟨u.le,v⟩ u
  simpa [shape] using j

theorem sine_slope (x : ℝ) (h : x ≠ 0) :
    HasDerivAt sine (4 * cos (x/2) * shape x / x^3) x := by
  have g := hasDerivAt_id' x
  have u : sin x = 2*sin (x/2)*cos (x/2) := by
    rw [← sin_two_mul,show 2 * (x / 2) = x by ring]
  have v : cos x = 2*cos (x/2)^2 - 1 := by
    rw [← cos_two_mul,show 2 * (x / 2) = x by ring]
  unfold sine
  convert (((g.sub g.sin).const_mul 2).div (g.pow 2) (pow_ne_zero 2 h)) using 1
  simp only [shape,Pi.pow_apply,Pi.sub_apply,u,v]
  field_simp
  ring

theorem top_pos : 0 < top := by unfold top; positivity

theorem sine_odd (x : ℝ) : sine (-x) = -sine x := by
  unfold sine
  rw [sin_neg]
  ring

theorem sine_pi : sine π = top := by
  rw [sine,top,sin_pi]
  have h := pi_pos
  field_simp
  ring


end ModularTime.SpectrumTest

