import Frontiers.path_capacity.extensions.MixedSpeed
import Frontiers.path_capacity.extensions.SuppliedDates

/-! Exact decision curve for a sender with arbitrary mixed paths, including the energy spread formulation for mixed orbits. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

variable [NeZero d]

theorem Orbit.motion {C : Clock d} (R : Orbit C) {L : ℝ} (b : C.spread ≤ L) :
    R.path.budget L := by
  intro n t h
  apply le_trans _ (((C.length_iff L).mpr b) n t h)
  apply sum_le_sum
  intro i _
  exact (R.turn_le (t i.castSucc) (t i.succ)).trans_eq
    (C.elapsed (t i.castSucc) (t i.succ)).symm

theorem unrestricted (R : Source Interval d)
    (μ ν : Measure Interval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ} (lo : 0 ≤ L) (b : R.budget L) {F G : CMat (Fin d)}
    (f : F.PosSemidef) (g : G.PosSemidef) (e : F + G = 1) :
    score (R.average μ) (R.average ν) F G ≤ 1/2 + sin (min L (π/2))/2 := by
  rcases le_total L (π/2) with h|h
  · rw [min_eq_left h]
    exact path_limit R μ ν lo h b f g e
  have p (m : Measure Interval) [IsProbabilityMeasure m] : (R.average m).PosSemidef := by
    simpa only [Source.average,weight,Measure.restrict_univ] using
      integral_ps m R.state Set.univ R.regular R.ps
  rw [min_eq_right h,sin_pi_div_two,show (1/2:ℝ)+1/2 = 1 by norm_num]
  exact perfect_limit (p μ) (p ν) (normalized R μ) (normalized R ν) f g e

theorem Orbit.sender {C : Clock d} (R : Orbit C)
    (μ ν : Measure Interval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L : ℝ} (b : C.spread ≤ L) {F G : CMat (Fin d)}
    (f : F.PosSemidef) (g : G.PosSemidef) (e : F + G = 1) :
    score (R.avg μ) (R.avg ν) F G ≤ 1/2 + sin (min L (π/2))/2 :=
  unrestricted R.path μ ν ((Real.sqrt_nonneg _).trans b) (R.motion b) f g e

omit [NeZero d] in
theorem sender_maximum (L : ℝ) (lo : 0 ≤ L) :
    let x := min L (π/2)
    let C := fast x
    C.spread ≤ L ∧ C.source.budget L ∧ (Axis.yes x).PosSemidef ∧ (Axis.no x).PosSemidef ∧
    Axis.yes x + Axis.no x = 1 ∧
    score (C.source.average (Measure.dirac start)) (C.source.average (Measure.dirac finish))
      (Axis.yes x) (Axis.no x) = 1/2 + sin x/2 ∧
    ∀ (n : ℕ) [NeZero n] (R : Source Interval n) (μ ν : Measure Interval)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (F G : CMat (Fin n)),
      R.budget L → F.PosSemidef → G.PosSemidef → F+G=1 →
      score (R.average μ) (R.average ν) F G ≤ 1/2 + sin x/2 := by
  intro x C
  have h : C.spread ≤ L := (fast_spread x (le_min lo (by positivity))).le.trans
    (min_le_left _ _)
  refine ⟨h,(C.length_iff L).mpr h,Axis.positive _,Axis.positive _,Axis.sum _,?_,
    fun _ _ R μ ν _ _ _ _ b f g e => unrestricted R μ ν lo b f g e⟩
  have m (t : Interval) : C.source.average (Measure.dirac t) = C.source.state t := by
    ext i j
    simp [Source.average]
  have w : Axis.answer x C = 1/2 + sin x/2 := fast_answer x
  rwa [m,m,← Orbit.pure_state,← Orbit.pure_state,← Orbit.point,← Orbit.point]

end
end DateBit
