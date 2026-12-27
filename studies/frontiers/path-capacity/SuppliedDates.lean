import Frontiers.path_capacity.extensions.DateOptimum

/-! Externally supplied dates beat every stationary mixed competitor at every strict interior budget. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

/-- At any budget up to π/2 use balanced populations, and let
the energy gap depend on the budget instead of fixing it at π. -/
def fast (L : ℝ) : Clock 2 where
  energy := ![0,2*L]
  p := fun _ => 1/2
  pos _ := by norm_num
  total := by norm_num [Fin.sum_univ_two]

theorem fast_spread (L : ℝ) (lo : 0 ≤ L) : (fast L).spread = L := by
  have v : (fast L).variance = L^2 := by
    simp [Clock.variance,Clock.mean,fast,Fin.sum_univ_two]
    ring
  rw [Clock.spread,v,Real.sqrt_sq lo]

theorem fast_answer (L : ℝ) : Axis.answer L (fast L) = 1/2 + sin L/2 := by
  rw [Axis.endpoint L _ (by simp [fast]),← Real.sqrt_mul ((fast L).pos 0),
    show (fast L).p 0 * (fast L).p 1 = (1/2:ℝ)^2 by simp [fast];ring,
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem strict {L : ℝ} (lo : 0 < L) (hi : L < π/2) :
    1/2 + L/π < Axis.answer L (fast L) := by
  rw [fast_answer]
  have h := Real.mul_lt_sin lo hi
  rw [div_mul_eq_mul_div] at h
  linarith [show 2*L/π=2*(L/π) by ring]

theorem separation {L : ℝ} (lo : 0 < L) (hi : L < π/2) :
    (fast L).source.budget L ∧
    (Axis.yes L).PosSemidef ∧ (Axis.no L).PosSemidef ∧ Axis.yes L + Axis.no L = 1 ∧
    ∀ (n : ℕ) (C : Clock n) (R : Orbit C) (μ ν : Measure Interval)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (F G : CMat (Fin n)),
      C.spread ≤ L → R.supplied μ ν → F.PosSemidef → G.PosSemidef → F+G=1 →
      score (R.avg μ) (R.avg ν) F G < Axis.answer L (fast L) :=
  ⟨((fast L).length_iff _).mpr (fast_spread L lo.le).le,Axis.positive _,Axis.positive _,
    Axis.sum L,fun _ _ R μ ν _ _ _ _ b h f g e =>
      (R.limit μ ν b h f g e).trans_lt (strict lo hi)⟩

theorem quarter : Axis.answer (π/4) (fast (π/4)) = 1/2 + √2/4 ∧
    Axis.answer (π/2) (Clock.pairClock (π/4)) = 3/4 := by
  rw [fast_answer,Real.sin_pi_div_four,pair_answer (π/4) (by positivity) (by linarith [pi_pos])]
  constructor
  · ring
  field_simp
  ring

end
end DateBit
