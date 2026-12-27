import Frontiers.path_capacity.extensions.ClockVariation

/-! Average a pair of opposite inequalities over the two arbitrary date laws. The unconditional second moment is exactly invariant because the mean is stationary. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

namespace Orbit
variable {C : Clock d} [NeZero d] (R : Orbit C) (μ ν : Measure Interval)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {S : CMat (Fin d)}

theorem branch {L : ℝ} (b : R.path.budget L) (s : S.IsHermitian)
    (n : ℕ) (a : ℝ) :
    (n:ℝ)*a*value (span C (half n) S) (R.avg μ) ≤ L^2 +
      a^2/2*value (momentPair C (half n) S) (R.avg μ) := by
  let X := span C (half n) S
  let Y := momentPair C (half n) S
  have x := sum_exists μ (value_cont R.path X)
  have y := sum_exists μ (value_cont R.path Y)
  have v := integral_mono (x.const_mul ((n:ℝ)*a))
    ((integrable_const (L^2)).add (y.const_mul (a^2/2))) (R.variation b s n a)
  simp only [Pi.add_apply] at v
  rw [integral_add (integrable_const _) (y.const_mul _),integral_const_mul,
    integral_const_mul,born_average,born_average] at v
  simpa [X,Y,avg] using v

theorem central {L : ℝ} (b : R.path.budget L) (h : R.quiet μ ν) (s : S.IsHermitian)
    (n : ℕ) (a : ℝ) :
    a*((n:ℝ)*value (span C (half n) S) (R.avg μ - R.avg ν)) ≤ 2*L^2 +
      a^2*value (S*S) (R.avg μ + R.avg ν) := by
  have v := add_le_add (R.branch μ b s n a) (R.branch ν b s n (-a))
  have m : value (momentPair C (half n) S) (R.avg μ + R.avg ν) =
      value (S*S) (R.avg μ + R.avg ν) + value (S*S) (R.avg μ + R.avg ν) := by
    rw [both_value,conserve C _ _ h,conserve C _ _ h]
  have add (F P N : CMat (Fin d)) :
      value F (P+N) = value F P + value F N := by
    rw [value,value,value,Matrix.mul_add,trace_add,Complex.add_re]
  have sub (F P N : CMat (Fin d)) :
      value F (P-N) = value F P - value F N := by
    rw [value,value,value,Matrix.mul_sub,trace_sub,Complex.sub_re]
  rw [add] at m
  rw [sub]
  linarith only [v,congrArg (fun y => a^2*y) m]

end Orbit

end
end DateBit
