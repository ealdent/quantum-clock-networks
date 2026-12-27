import Frontiers.path_capacity.extensions.DateResponse

/-! Exact optimum for one balanced bit of a date at every nonnegative energy spread budget. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open Clock

theorem perfect_limit {P N F G : CMat (Fin d)} (p : P.PosSemidef) (n : N.PosSemidef)
    (u : P.trace = 1) (v : N.trace = 1)
    (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) :
    score P N F G ≤ 1 := by
  have l := congrArg (fun A => value A P) e
  have r := congrArg (fun A => value A N) e
  have a := product p g
  have b := product n f
  simp only [score,value,add_mul,one_mul,trace_add,u,v,
    Complex.one_re,Complex.add_re] at *
  linarith

theorem pair_answer (L : ℝ) (lo : 0 ≤ L) (hi : L ≤ π/2) :
    Axis.answer (π/2) (pairClock L) = 1/2 + L/π := by
  rw [Axis.endpoint _ _ (by simp [pairClock];ring),Real.sin_pi_div_two,mul_one]
  have m : (pairClock L).spread^2 = (pairClock L).p 0 * (pairClock L).p 1 * π^2 := by
    rw [spread,Real.sq_sqrt (variance_pos _)]
    simp [variance,mean,pairClock,Fin.sum_univ_two]
    ring
  rw [pair_spread L lo hi] at m
  have t : (pairClock L).p 0*(pairClock L).p 1 = (L/π)^2 := by
    rw [div_pow,eq_div_iff (by positivity : π^2 ≠ 0)]
    exact m.symm
  rw [← Real.sqrt_mul ((pairClock L).pos 0),t,Real.sqrt_sq (div_nonneg lo pi_pos.le)]

/-- The two-level pure optimum of the stationary Holevo problem is
also a single-use optimizer, even against arbitrary mixed orbits. -/
theorem maximum (L : ℝ) (lo : 0 ≤ L) :
    let l := min L (π/2)
    let B := pairClock l
    (Orbit.pure B).supplied (Measure.dirac start) (Measure.dirac finish) ∧
    B.spread ≤ L ∧ (Axis.yes (π/2)).PosSemidef ∧ (Axis.no (π/2)).PosSemidef ∧
    Axis.yes (π/2) + Axis.no (π/2) = 1 ∧
    Axis.answer (π/2) B = min (1/2 + L/π) 1 ∧
    ∀ (n : ℕ) (C : Clock n) (R : Orbit C) (μ ν : Measure Interval)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (F G : CMat (Fin n)),
      C.spread ≤ L → R.supplied μ ν → F.PosSemidef → G.PosSemidef → F+G=1 →
      score (R.avg μ) (R.avg ν) F G ≤ Axis.answer (π/2) B := by
  intro l B
  have a : 0 ≤ l := le_min lo (by positivity)
  have b : l ≤ π/2 := min_le_right _ _
  have t : Axis.answer (π/2) B = min (1/2 + L/π) 1 := by
    rw [pair_answer l a b]
    rcases le_total L (π/2) with h|h
    · rw [show l = L from min_eq_left h,min_eq_left]
      have z : L/π ≤ 1/2 := (div_le_iff₀ pi_pos).mpr (by linarith)
      linarith
    rw [show l = π/2 from min_eq_right h,min_eq_right]
    · field_simp
      ring
    have z : 1/2 ≤ L/π := (le_div_iff₀ pi_pos).mpr (by linarith)
    linarith
  refine ⟨(Orbit.endpoints B).mpr (RemoteTime.maximum a b).1,
    (pair_spread l a b).le.trans (min_le_left _ _),Axis.positive _,Axis.positive _,
    Axis.sum _,t,?_⟩
  intro n C R μ ν _ _ F G cap h f g e
  rw [t]
  exact le_min (R.limit μ ν cap h f g e)
    (perfect_limit (R.positive μ) (R.positive ν) (R.normalized μ) (R.normalized ν) f g e)

end
end DateBit
