import Frontiers.path_capacity.extensions.MixedAngle

/-! Mixed qubit upper bound for arbitrary Borel dates. Small gaps are limited by the coherence left for the failures. Large gaps are limited by the angular speed. -/
namespace MixedDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {C : Clock 2}

open SignalRead DateBit ChosenDate
open Filter Topology

variable {R : Orbit C} {L q x r : ℝ} {M : CMat (Fin 2)}
    {τ : Measure Interval} [IsProbabilityMeasure τ]

namespace Fit
variable (H : Fit L q x)
include H

theorem short (m : q ≤ r) (k : delivers R τ r M) (p : 0 < frequency C)
    (a : frequency C < x) : radius R ≤ L/x := by
  rcases H.edge with w|w
  · rw [w,div_self H.lo.ne']
    exact at_most R
  have b := a.trans_le H.hi
  have z := cos_pos_of_mem_Ioo (x:=frequency C) ⟨by linarith,b⟩
  have f : 0 ≤ radius R := by unfold radius;positivity
  have u := (mul_le_mul_of_nonneg_right m
    (show 0 ≤ 1 + radius R * cos (frequency C) by positivity)).trans (loss k p b.le)
  have t := le_of_mul_le_mul_left (u.trans w) H.keep
  have d := le_of_add_le_add_left t
  have e : cos x ≤ cos (frequency C) :=
    cos_le_cos_of_nonneg_of_le_pi p.le (by linarith [H.hi]) a.le
  exact le_of_mul_le_mul_right
    (d.trans (mul_le_mul_of_nonneg_left e (div_nonneg H.lo.le H.pos.le))) z

theorem visibility (m : q ≤ r) (k : delivers R τ r M) (l : R.path.budget L)
    {s : ℝ} (u : |s| ≤ 1) : sin (R.step s) ≤ L * gain x := by
  rw [sine]
  have f : 0 ≤ radius R := by unfold radius;positivity
  have b : 0 ≤ frequency C := abs_nonneg _
  have g := gain_pos H.pos H.hi
  rcases b.eq_or_lt with a|a
  · rw [← a,zero_mul,sin_zero,abs_zero,mul_zero]
    exact mul_nonneg H.lo.le g.le
  rcases lt_or_ge (frequency C) x with t|t
  · have w : |frequency C| ≤ π/2 := by rw [abs_of_pos a];exact (t.trans_le H.hi).le
    have j := sin_cap w u
    rw [abs_of_pos a] at j
    have z := j.trans (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos]) H.hi t.le)
    rw [gain,← mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul (H.short m k a t) z (abs_nonneg _) (div_nonneg H.lo.le H.pos.le)
  have v := cap H.pos H.hi u (t.trans (le_abs_self _))
  rw [abs_of_pos a] at v
  refine (mul_le_mul_of_nonneg_left v f).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((motion R L).mp l) g.le

theorem upper (m : q ≤ r) (k : delivers R τ r M) (l : R.path.budget L)
    (μ ν : Measure Interval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F G : CMat (Fin 2)} (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) :
    score (R.avg μ) (R.avg ν) F G ≤ bound L x := by
  obtain ⟨a,b,w,z⟩ := witness μ ν R.path F
  have t := (le_abs_self _).trans (fidelity (R.path.ps a) (R.path.ps b)
    (R.path.tr a) (R.path.tr b) f g e)
  have j : turn (R.path.state a) (R.path.state b) = R.step (b.val-a.val) := R.elapsed _ _
  rw [j] at t
  rw [Orbit.avg,Orbit.avg,identity μ ν _ e,bound]
  linarith only [w,z,t.trans (H.visibility m k l (duration a b))]

end Fit

end
end MixedDate
