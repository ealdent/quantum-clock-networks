import Frontiers.path_capacity.extensions.SelectedDetector

/-! A clock, date laws and actual kept fraction allow an optimal experiment exactly when the endpoint, two-energy and rate tests pass. All conditions refer to the original physical system. -/
namespace ChosenDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead DateBit

variable {C : Clock d} {x q L r : ℝ}

/-- A strategy attaining the optimum under a minimum rate q, using the actual
retention rate r, the stated clock, and the two given conditional date laws. -/
def wins (C : Clock d) (L q r : ℝ) (μ ν : Measure Interval) : Prop :=
  C.source.budget L ∧ possibleAt C (mixture μ ν) r ∧
  ∃ F G : CMat (Fin d), F.PosSemidef ∧ G.PosSemidef ∧ F+G=1 ∧
    score (C.source.average μ) (C.source.average ν) F G = best L q

theorem exchange_labels (μ ν : Measure Interval) (w : wins C L q r μ ν) : wins C L q r ν μ := by
  obtain ⟨b,k,F,G,f,g,h,e⟩ := w
  rw [mixture,add_comm,← mixture] at k
  refine ⟨b,k,G,F,g,f,(add_comm G F).trans h,?_⟩
  rw [score,add_comm]
  exact e

theorem read_pair {A : Clock 2} (lo : 0 ≤ L) (h : 0 < x)
    (a : A.energy 1 - A.energy 0 = 2*x) (m : A.p 0 * A.p 1 = (L/(2*x))^2) :
    score (A.source.average (Measure.dirac start)) (A.source.average (Measure.dirac finish))
      (Axis.yes x) (Axis.no x) = bound L x := by
  have w (t : Interval) : A.source.average (Measure.dirac t) = A.source.state t := by
    ext i j
    simp [Source.average]
  have z := Axis.endpoint x A a
  rw [Axis.answer,Orbit.point,Orbit.point,Orbit.pure_state,Orbit.pure_state,
    ← Real.sqrt_mul (A.pos 0),m,Real.sqrt_sq (by positivity)] at z
  rw [w,w,z,bound,gain]
  ring

open Doublet

theorem sufficient [NeZero d] (l : 0 < L) (v : L ≤ π/2) (p : 0 < q) (u : q ≤ 1)
    (m : q ≤ r) (s : spectrum C L (step L q)) (k : r*(1+cos (step L q)) ≤ 1) :
    wins C L q r (Measure.dirac start) (Measure.dirac finish) := by
  let x := step L q
  have y := valid l.le v p u
  obtain ⟨e,a,t⟩ := label y.pos s
  have b := budget l.le y.pos s
  have z := Doublet.filter C e a (p.le.trans m) y.pos.le y.hi k
  rw [← ends] at z
  let F := Doublet.lift C e (Axis.yes x)
  have f : F.PosSemidef := (Axis.positive _).mul_mul_conjTranspose_same _
  have g : (1-F).PosSemidef := complete C e (Axis.positive _) (Axis.sum x)
  refine ⟨b,z,F,1-F,f,g,by abel,?_⟩
  rw [best,min_eq_left v]
  exact (lift_score C e (Axis.sum x)).trans (read_pair l.le y.pos a t)

/-- The complete classification at positive budgets through the orthogonalization
length. The statement asks for existence of a matching preparation and receiver
on the given clock, not uniqueness of those devices. -/
theorem classification [NeZero d] (l : 0 < L) (v : L ≤ π/2) (p : 0 < q)
    (u : q ≤ 1) (m : q ≤ r)
    (μ ν : Measure Interval) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    wins C L q r μ ν ↔
    exactDates μ ν ∧ spectrum C L (step L q) ∧ r*(1+cos (step L q)) ≤ 1 := by
  constructor
  · rintro ⟨b,k,F,G,f,g,h,z⟩
    obtain ⟨t,_,s,a,_⟩ := exact μ ν l v p u m b k f g h z
    exact ⟨t,s,a⟩
  rintro ⟨t,s,a⟩
  have w := sufficient l v p u m s a
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact w
  exact exchange_labels _ _ w

end
end ChosenDate
