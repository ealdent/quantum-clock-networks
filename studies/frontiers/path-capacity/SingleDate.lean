import Frontiers.path_capacity.extensions.DateEstimate
import Frontiers.path_capacity.extensions.DateArc

/-! A single-use limit for any balanced question about a date, with arbitrary finite dimension, mixed signals, continuous date distributions and an unrestricted binary measurement. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

namespace Orbit
variable {C : Clock d} (R : Orbit C) (μ ν : Measure Interval)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def dist (C : Clock d) (i) := |C.energy i - C.mean|

theorem second : value (radius (dist C) * radius (dist C)) (R.avg μ) = C.variance := by
  simp only [value,trace,diag_apply,radius,diagonal_mul_diagonal,diagonal_mul,
    R.population,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re,Clock.variance]
  apply sum_congr rfl
  intro i _
  rw [dist,← sq,sq_abs,mul_comm]

theorem budget {L : ℝ} (b : C.spread ≤ L) :
    value (radius (dist C) * radius (dist C)) (R.avg μ + R.avg ν) ≤ 2*L^2 := by
  have e : C.spread^2 = C.variance := Real.sq_sqrt C.variance_pos
  have g := pow_le_pow_left₀ (Real.sqrt_nonneg C.variance) b 2
  rw [value,Matrix.mul_add,trace_add,Complex.add_re]
  change value (radius (dist C) * radius (dist C)) (R.avg μ) +
    value (radius (dist C) * radius (dist C)) (R.avg ν) ≤ _
  rw [R.second,R.second]
  change C.spread^2 ≤ L^2 at g
  linarith

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem same_radius (h : R.quiet μ ν) (i j)
    (t : (R.avg μ + R.avg ν) j i ≠ 0) : dist C i = dist C j := by
  have e : C.energy j = C.energy i := Classical.byContradiction (fun m => t (h _ _ m))
  rw [dist,dist,e]

theorem separated (h : R.quiet μ ν) (i j)
    (k : (R.avg μ - R.avg ν) j i ≠ 0) : π ≤ dist C i + dist C j := by
  have q := R.gap μ ν h j i k
  rw [abs_sub_comm] at q
  exact q.trans (by
    simpa only [dist,abs_sub_comm C.mean] using abs_sub_le (C.energy i) C.mean (C.energy j))

theorem advantage {L : ℝ} (b : C.spread ≤ L) (h : R.quiet μ ν)
    {F G : CMat (Fin d)} (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) :
    |score (R.avg μ) (R.avg ν) F G - 1/2| ≤ L/π := by
  rw [bias (R.normalized μ) (R.normalized ν) e,add_sub_cancel_left,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_div_iff₀ (by norm_num) pi_pos]
  have w := estimate (dist C) (R.positive μ) (R.positive ν)
    (R.same_radius μ ν h) (R.separated μ ν h) ((Real.sqrt_nonneg _).trans b) (R.budget μ ν b)
    (F-G) (f.1.sub g.1) (moment_bound (R.positive μ) (R.positive ν)
      (R.normalized μ) (R.normalized ν) f g e)
  rw [abs_mul,abs_of_pos pi_pos] at w
  linarith only [w]

end Orbit

end
end DateBit
