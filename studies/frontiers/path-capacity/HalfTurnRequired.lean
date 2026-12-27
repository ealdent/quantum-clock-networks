import Frontiers.path_capacity.extensions.ActiveGap

/-! In a finite mixed orbit, attaining a positive linear optimum requires an observable difference at a half-turn gap. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

open Filter Topology

namespace Orbit

variable {C : Clock d} [NeZero d] (R : Orbit C) (μ ν : Measure Interval)
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {F G : CMat (Fin d)} {r L : ℝ}

theorem adjusted (b : R.path.budget L) (h : R.quiet μ ν) (hr : 0 < r) (q : r ≤ 1)
    (v : ∀ i j, (R.avg μ - R.avg ν) i j ≠ 0 →
      π ≤ |(scale C r).energy i - (scale C r).energy j|)
    (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) :
    L * (π * value (F-G) (R.avg μ - R.avg ν)) ≤ r*(4*L^2) := by
  let S := probe (scale C r) (F-G)
  have s : S.IsHermitian := probe_star _ _ (f.1.sub g.1)
  have t := (probe_cost (scale C r) (F-G) (f.1.sub g.1)
    ((R.positive μ).add (R.positive ν)) (quiet_scale C r h)).trans
    (moment_bound (R.positive μ) (R.positive ν) (R.normalized μ) (R.normalized ν) f g e)
  apply le_of_tendsto ((signal _ _ (R.gap μ ν h)).const_mul L)
  apply Filter.Eventually.of_forall
  intro n
  have w := (R.central μ ν b h s n L).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left t (sq_nonneg L)) _)
  rw [rescale C hr q _ _ v]
  unfold S at w
  linarith only [mul_le_mul_of_nonneg_left w hr.le]

theorem requires_half_turn (lo : 0 < L) (b : R.path.budget L) (h : R.quiet μ ν)
    (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1)
    (win : score (R.avg μ) (R.avg ν) F G = 1/2 + L/π) :
    ∃ i j, (R.avg μ - R.avg ν) i j ≠ 0 ∧ |C.energy i-C.energy j| = π := by
  by_contra! u
  obtain ⟨r,hr,v,m⟩ := floor_gap C (R.avg μ - R.avg ν)
    (fun i j a => (R.gap μ ν h i j a).lt_of_ne (Ne.symm (u i j a)))
  have z := R.adjusted μ ν b h hr v.le m f g e
  rw [bias (R.normalized μ) (R.normalized ν) e] at win
  have k := (eq_div_iff pi_ne_zero).mp (add_left_cancel win)
  linarith only [z,congrArg (fun a : ℝ => L*a) k,
    mul_lt_mul_of_pos_right v (sq_pos_of_pos lo)]

end Orbit

end
end DateBit
