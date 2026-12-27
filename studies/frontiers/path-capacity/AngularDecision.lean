import Frontiers.path_capacity.extensions.DateLimit

/-! One fair date bit at fixed Bures length. No energy variance bound is needed, even for mixed clocks with large inactive energy spread. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

variable {C : Clock d}

namespace Orbit
variable [NeZero d] (R : Orbit C) (μ ν : Measure Interval)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F G : CMat (Fin d)}

theorem angular_limit {L : ℝ} (lo : 0 ≤ L) (b : R.path.budget L) (h : R.quiet μ ν)
    (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) :
    |score (R.avg μ) (R.avg ν) F G - 1/2| ≤ L/π := by
  let A := F-G
  let z := π * value A (R.avg μ - R.avg ν)
  have k := moment_bound (R.positive μ) (R.positive ν)
    (R.normalized μ) (R.normalized ν) f g e
  have u := (R.balance μ ν b h (f.1.sub g.1) (z/4)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left k (sq_nonneg _)) _)
  change z/4*z ≤ 2*L^2+(z/4)^2*2 at u
  have w : |z| ≤ 4*L := by nlinarith only [u,sq_abs z,abs_nonneg z,lo]
  rw [bias (R.normalized μ) (R.normalized ν) e,add_sub_cancel_left,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_div_iff₀ (by norm_num) pi_pos]
  unfold z A at w
  rw [abs_mul,abs_of_pos pi_pos] at w
  linarith only [w]

theorem stationary {L : ℝ} (lo : 0 ≤ L) (b : R.path.budget L) (h : R.supplied μ ν)
    (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) :
    score (R.avg μ) (R.avg ν) F G ≤ min (1/2 + L/π) 1 := by
  refine le_min ?_ (perfect_limit (R.positive μ) (R.positive ν) (R.normalized μ)
    (R.normalized ν) f g e)
  have w := (le_abs_self _).trans (R.angular_limit μ ν lo b (R.necessary μ ν h) f g e)
  linarith only [w]

end Orbit

theorem angular_maximum (L : ℝ) (lo : 0 ≤ L) :
    let B := Clock.pairClock (min L (π/2))
    (Orbit.pure B).supplied (Measure.dirac start) (Measure.dirac finish) ∧
    (Orbit.pure B).path.budget L ∧
    (Axis.yes (π/2)).PosSemidef ∧ (Axis.no (π/2)).PosSemidef ∧
    Axis.yes (π/2) + Axis.no (π/2) = 1 ∧
    Axis.answer (π/2) B = min (1/2 + L/π) 1 ∧
    ∀ (n : ℕ) [NeZero n] (C : Clock n) (R : Orbit C) (μ ν : Measure Interval)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (F G : CMat (Fin n)),
      R.path.budget L → R.supplied μ ν → F.PosSemidef → G.PosSemidef → F+G=1 →
      score (R.avg μ) (R.avg ν) F G ≤ Axis.answer (π/2) B := by
  intro B
  obtain ⟨h,b,f,g,e,t,_⟩ := maximum L lo
  refine ⟨h,(Orbit.pure B).motion b,f,g,e,t,?_⟩
  intro n _ C R μ ν _ _ F G k a p q m
  rw [t]
  exact R.stationary μ ν lo k a p q m

theorem angular_separation {L : ℝ} (lo : 0 < L) (hi : L < π/2) :
    Axis.answer (π/2) (Clock.pairClock L) < Axis.answer L (fast L) := by
  rw [pair_answer L lo.le hi.le]
  exact strict lo hi

end
end DateBit
