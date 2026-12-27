import Frontiers.path_capacity.extensions.SingleDate

/-! The energy bound applies to reading only the partner of a stationary mixed pair. At the two endpoints it specializes exactly to the pure preparation problem. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

namespace Orbit
variable {C : Clock d} (R : Orbit C) (μ ν : Measure Interval)

/-- The distribution of the date is the half-half mixture of its laws
conditional on the correct answer. Matching only the date and the signal
suffices for the bound. The label need not be reported by the reader. -/
def supplied : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (B : Joint C J) (D : Reader J),
    ∀ s, MeasurableSet s →
      read B.state (D.E s) + read B.state (D.E s) =
        weight μ R.state s + weight ν R.state s

theorem necessary (h : R.supplied μ ν) : R.quiet μ ν := by
  obtain ⟨J,f,e,B,D,w⟩ := h
  have a := w Set.univ MeasurableSet.univ
  rw [D.all] at a
  have eq : R.avg μ + R.avg ν = read B.state 1 + read B.state 1 := by
    simpa only [weight,Measure.restrict_univ,avg,Source.average,path] using a.symm
  intro i j k
  rw [eq,Matrix.add_apply,marginal B i j k,add_zero]

theorem limit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {L : ℝ}
    (b : C.spread ≤ L) (h : R.supplied μ ν)
    {F G : CMat (Fin d)} (f : F.PosSemidef) (g : G.PosSemidef) (e : F+G=1) :
    score (R.avg μ) (R.avg ν) F G ≤ 1/2 + L/π := by
  have w := (le_abs_self _).trans (R.advantage μ ν b (R.necessary μ ν h) f g e)
  linarith

def pure (C : Clock d) : Orbit C where
  init := C.source.state start
  ps := C.source.ps start
  diag i := by
    have t : ((√(C.p i)):ℂ)^2 = C.p i := by exact_mod_cast Real.sq_sqrt (C.pos i)
    simp [C.cell,wave,← sq,t]

theorem pure_state (C : Clock d) (t : Interval) : (pure C).state t = C.source.state t := by
  ext i j
  rw [cell,C.cell]
  simp [pure,C.cell,start,show wave 0 = 1 by simp [wave]]

theorem point (t : Interval) : R.avg (Measure.dirac t) = R.state t := by
  ext i j
  simp [avg,Source.average,path]

theorem endpoints (C : Clock d) : (pure C).supplied (Measure.dirac start)
    (Measure.dirac finish) ↔ available C balanced := by
  have u (s : Set Interval) (hs : MeasurableSet s) :
      event C balanced s + event C balanced s =
      weight (Measure.dirac start) (pure C).state s +
        weight (Measure.dirac finish) (pure C).state s := by
    ext i j
    simp only [event,weight,Matrix.add_apply,Matrix.of_apply,← integral_indicator hs,
      pure_state,Clock.endpoint_average,integral_dirac]
    ring
  constructor
  · rintro ⟨J,f,e,B,D,w⟩
    refine ⟨J,f,e,B,D,fun s hs => ?_⟩
    have m := (w s hs).trans (u s hs).symm
    ext i j
    have p := congrArg (fun M => M i j) m
    simp only [Matrix.add_apply] at p
    linear_combination p/2
  rintro ⟨J,f,e,B,D,w⟩
  refine ⟨J,f,e,B,D,fun s hs => ?_⟩
  rw [w s hs]
  exact u s hs

end Orbit

end
end DateBit
