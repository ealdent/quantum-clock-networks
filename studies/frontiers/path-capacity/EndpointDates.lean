import Frontiers.path_capacity.extensions.HalfTurnRequired

/-! An active half-turn gap forces both conditional date laws onto the endpoints of the original interval. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

variable (μ ν : Measure Interval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def extreme := ∀ᵐ t ∂μ, t = start ∨ t = finish

omit [IsProbabilityMeasure μ] in
theorem phase_opposite (x : ℝ) : phase μ (-x) = star (phase μ x) := by
  simp only [phase,neg_mul,wave_neg,Complex.star_def,integral_conj]

theorem signs : (phase μ π).im ≤ 0 ∧ ((phase μ π).im = 0 → extreme μ) := by
  have k := integral_im (sum_exists μ (f := fun t : Interval => wave (π*t.val))
    (by unfold wave;fun_prop))
  have e (x) : (wave x).im = -sin x := (Complex.exp_ofReal_mul_I_im _).trans (sin_neg _)
  change (∫ t : Interval, (wave (π*t.val)).im ∂μ) = (phase μ π).im at k
  simp only [e,integral_neg] at k
  have p : 0 ≤ fun t : Interval => sin (π*t.val) := fun t =>
    sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le t.property.1)
      (mul_le_of_le_one_right pi_pos.le t.property.2)
  rw [← k]
  refine ⟨neg_nonpos.mpr (integral_nonneg p),fun v => ?_⟩
  have m := (integral_eq_zero_iff_of_nonneg p (sum_exists μ (by fun_prop))).mp
    (neg_eq_zero.mp v)
  unfold extreme
  filter_upwards [m] with t h
  rcases t.property.1.eq_or_lt with a|a
  · exact .inl (Subtype.ext a.symm)
  rcases t.property.2.eq_or_lt with b|b
  · exact .inr (Subtype.ext b)
  exact ((sin_pos_of_pos_of_lt_pi (mul_pos pi_pos a)
    (mul_lt_of_lt_one_right pi_pos b)).ne h.symm).elim

theorem either_end (e : phase μ π + phase ν π = 0) :
    extreme μ ∧ extreme ν := by
  have a := congrArg Complex.im e
  rw [Complex.add_im,Complex.zero_im] at a
  exact ⟨(signs μ).2 (by linarith [(signs μ).1,(signs ν).1]),
    (signs ν).2 (by linarith [(signs μ).1,(signs ν).1])⟩

namespace Orbit
variable {C : Clock d} [NeZero d] (R : Orbit C)

omit [NeZero d] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem cancel (h : R.quiet μ ν) (i j) (k : (R.avg μ - R.avg ν) i j ≠ 0)
    (w : |C.energy i-C.energy j| = π) : phase μ π + phase ν π = 0 := by
  have ne : C.energy i ≠ C.energy j := by
    intro u
    rw [u,sub_self,abs_zero] at w
    exact pi_ne_zero w.symm
  have m := h i j ne
  simp only [Matrix.add_apply,R.avg_cell,← mul_add] at m
  have y : phase μ (C.energy i-C.energy j) + phase ν (C.energy i-C.energy j) = 0 := by
    apply (mul_eq_zero.mp m).resolve_left
    intro v
    simp [Matrix.sub_apply,avg_cell,v] at k
  rcases abs_eq pi_pos.le |>.mp w with a|a
  · rwa [a] at y
  rw [a,phase_opposite,phase_opposite,← star_add] at y
  exact star_eq_zero.mp y

end Orbit

end
end DateBit
