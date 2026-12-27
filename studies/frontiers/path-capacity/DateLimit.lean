import Frontiers.path_capacity.extensions.MeanVariation
import Frontiers.path_capacity.extensions.ProbeMoment
import Frontiers.path_capacity.extensions.DateSlope

/-! The limit is taken only in finite matrix sums. No derivative or smoothness of the date laws is assumed, including at atoms. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

open Filter Topology

variable {C : Clock d}

theorem signal (A P : CMat (Fin d)) (h : ∀ i j, P i j ≠ 0 → π ≤ |C.energy i-C.energy j|) :
    Tendsto (fun n : ℕ => (n:ℝ) * value (span C (half n) (probe C A)) P)
      atTop (𝓝 (π * value A P)) := by
  have w : Tendsto (fun n : ℕ => (n:ℂ) * (span C (half n) (probe C A) * P).trace)
      atTop (𝓝 ((π:ℂ) * (A*P).trace)) := by
    simp only [trace,diag_apply,Matrix.mul_apply,Finset.mul_sum,← mul_assoc]
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro j _
    by_cases e : P j i = 0
    · simp [e]
    have t := h j i e
    rw [abs_sub_comm] at t
    exact (slope C A _ _ t).mul_const _
  simpa only [value,Function.comp_def,Complex.re_ofReal_mul,← Complex.ofReal_natCast] using
    Complex.continuous_re.continuousAt.tendsto.comp w

namespace Orbit

variable [NeZero d] (R : Orbit C) (μ ν : Measure Interval)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : CMat (Fin d)}

theorem balance {L : ℝ} (b : R.path.budget L) (h : R.quiet μ ν)
    (s : A.IsHermitian) (a : ℝ) :
    a * (π * value A (R.avg μ - R.avg ν)) ≤ 2*L^2 +
      a^2 * value (A*A) (R.avg μ + R.avg ν) := by
  apply le_of_tendsto ((signal _ _ (R.gap μ ν h)).const_mul a)
  apply Filter.Eventually.of_forall
  intro n
  have u := probe_cost C A s ((R.positive μ).add (R.positive ν)) h
  exact (R.central μ ν b h (probe_star C A s) n a).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left u (sq_nonneg _)) _)

end Orbit

end
end DateBit
