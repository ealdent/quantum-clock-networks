import Frontiers.path_capacity.extensions.MixedOrbit

/-! A shared stationary mean removes every sub-half-turn coherence. Coherences within one energy, including degenerate blocks, do not depend on the date. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead
variable (μ ν : Measure Interval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def phase (x : ℝ) := ∫ t : Interval, wave (x*t.val) ∂μ

theorem arc (x : ℝ) (h : |x| < π) : 0 < (wave (-x/2)*phase μ x).re := by
  let f (t : Interval) := wave (-x/2)*wave (x*t.val)
  have u : Integrable f μ := sum_exists μ (by unfold f wave;fun_prop)
  have l : (fun _ : Interval => cos (|x|/2)) ≤ fun t => (f t).re := by
    intro t
    change cos (|x|/2) ≤ (wave (-x/2)*wave (x*t.val)).re
    rw [← wave_add,wave_re,← Real.cos_abs (-x/2+x*t.val)]
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [h,pi_pos])
    rw [show -x/2 + x*t.val = x*(t.val-1/2) by ring,abs_mul]
    have m : |t.val-1/2| ≤ 1/2 :=
      abs_le.mpr ⟨by linarith [t.property.1],by linarith [t.property.2]⟩
    linarith only [mul_le_mul_of_nonneg_left m (abs_nonneg x)]
  have m := integral_mono (integrable_const _) u.re l
  rw [integral_re u] at m
  simpa only [phase,f,integral_const_mul] using
    lt_of_lt_of_le (show 0 < ∫ _ : Interval, cos (|x|/2) ∂μ by
      simpa using cos_pos_of_mem_Ioo (x := |x|/2)
        ⟨by linarith [pi_pos,abs_nonneg x],by linarith⟩) m

theorem half_turn {x : ℝ} (h : phase μ x + phase ν x = 0) : π ≤ |x| := by
  by_contra! t
  have a := congrArg (fun z => (wave (-x/2) * z).re) h
  simp only [mul_add,Complex.add_re,mul_zero,Complex.zero_re] at a
  linarith only [a,arc μ x t,arc ν x t]

namespace Orbit
variable {C : Clock d} (R : Orbit C)

/-- Under a fair binary prior the unconditional mean is stationary
exactly when the sum of the two conditional states commutes with H. -/
def quiet := C.quiet (R.avg μ + R.avg ν)

theorem gap (h : R.quiet μ ν) (i j : Fin d) (k : (R.avg μ - R.avg ν) i j ≠ 0) :
    π ≤ |C.energy i - C.energy j| := by
  have n : C.energy i ≠ C.energy j := by
    intro a
    rw [Matrix.sub_apply,R.kept μ a,R.kept ν a,sub_self] at k
    exact k rfl
  have m := h i j n
  simp only [Matrix.add_apply,R.avg_cell,← mul_add] at m
  apply half_turn μ ν
  apply (mul_eq_zero.mp m).resolve_left
  intro e
  simp [Matrix.sub_apply,avg_cell,e] at k

end Orbit

end
end DateBit
