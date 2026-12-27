import Frontiers.path_capacity.extensions.MixedEndpoints

/-! At a positive budget through π/2, equality forces the fair bit to identify the two exact endpoints, up to exchanging the two labels. This statement allows arbitrary mixed signals. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

def exactDates (μ ν : Measure Interval) :=
  (μ = Measure.dirac start ∧ ν = Measure.dirac finish) ∨
  (μ = Measure.dirac finish ∧ ν = Measure.dirac start)

namespace Orbit
variable {C : Clock d} [NeZero d] (R : Orbit C) (μ ν : Measure Interval)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem exact {L : ℝ} (lo : 0 < L) (b : R.path.budget L) (h : R.quiet μ ν)
    {F G : CMat (Fin d)} (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1)
    (win : score (R.avg μ) (R.avg ν) F G = 1/2 + L/π) : exactDates μ ν := by
  obtain ⟨i,j,k,t⟩ := R.requires_half_turn μ ν lo b h f g e win
  have z := R.cancel μ ν h i j k t
  obtain ⟨a,v⟩ := either_end μ ν z
  have m := opposite μ ν z
  have u : R.quiet (Measure.dirac start) (Measure.dirac finish) := by
    unfold quiet
    rw [R.point,R.point,← R.total μ ν z]
    exact h
  have w := R.angular_limit _ _ lo.le b u f g e
  rw [R.point,R.point] at w
  have s := R.shrinks μ ν z e
  rw [win,add_sub_cancel_left] at s
  have x : 1 ≤ |2*early μ-1| := by
    have p := mul_le_mul_of_nonneg_left w (abs_nonneg (2*early μ-1))
    rw [← abs_mul,← s,abs_of_pos (div_pos lo pi_pos)] at p
    exact le_of_mul_le_mul_right (by simpa using p :
      1*(L/π) ≤ |2*early μ-1| * (L/π)) (div_pos lo pi_pos)
  have p : 0 ≤ early μ := measureReal_nonneg
  have q : 0 ≤ early ν := measureReal_nonneg
  rcases le_total 0 (2*early μ-1) with y|y
  · rw [abs_of_nonneg y] at x
    exact .inl ⟨at_start μ a (by linarith),at_end ν v (by linarith)⟩
  rw [abs_of_nonpos y] at x
  exact .inr ⟨at_end μ a (by linarith),at_start ν v (by linarith)⟩

end Orbit

end
end DateBit
