import Frontiers.path_capacity.extensions.ClockMeasures

/-! Read only the complementary system. Tracing it out after averaging all outcomes leaves a stationary mean on the target, whatever the chosen POVM. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

/-- A normalized POVM. All reported dates are kept. -/
structure Reader (J : Type) [Fintype J] [DecidableEq J] where
  E : Set Interval → CMat J
  pos : ∀ s, MeasurableSet s → (E s).PosSemidef
  all : E Set.univ = 1
  sigma : ∀ B : ℕ → Set Interval, (∀ n, MeasurableSet (B n)) →
    (Pairwise fun i j => Disjoint (B i) (B j)) →
    ∀ a b, HasSum (fun n => E (B n) a b) (E (⋃ n, B n) a b)

/-- Finite arbitrary mixed joint state. Additive stationarity is stated
in the two energy bases and allows all coherence inside each shell. -/
structure Joint (C : Clock d) (J : Type) [Fintype J] where
  energy : J → ℝ
  state : CMat (Fin d × J)
  pos : state.PosSemidef
  tr : state.trace = 1
  steady : ∀ i j a b, C.energy i + energy a ≠ C.energy j + energy b →
    state (i,a) (j,b) = 0

def read (ρ : CMat (Fin d × J)) (F : CMat J) : CMat (Fin d) :=
  Matrix.of fun i j => ∑ a, ∑ b, ρ (i,a) (j,b) * F b a

def event (C : Clock d) (μ : Measure Interval) := weight μ C.source.state

variable {C : Clock d} {μ : Measure Interval}

/-- Equality of the unnormalized conditional states for every date
event. In particular their traces are the probabilities of the events. -/
def supplies (R : Joint C J) (D : Reader J) (μ : Measure Interval) : Prop :=
  ∀ s, MeasurableSet s → read R.state (D.E s) = event C μ s

def available (C : Clock d) (μ : Measure Interval) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (R : Joint C J) (D : Reader J),
    supplies R D μ

theorem event_all : event C μ Set.univ = C.source.average μ := by
  ext i j
  simp [event,weight,PathMoments.Source.average]

theorem read_total (ρ : CMat (Fin d × J)) (i j) :
    read ρ 1 i j = ∑ a, ρ (i,a) (j,a) := by
  simp [read,Matrix.one_apply]

theorem marginal (R : Joint C J) : C.quiet (read R.state 1) := by
  intro i j ne
  rw [read_total]
  exact sum_eq_zero fun a _ => R.steady i j a a (fun t => ne (add_right_cancel t))

theorem necessary (h : available C μ) : C.quiet (C.source.average μ) := by
  obtain ⟨T,f,e,R,D,w⟩ := h
  have b := w Set.univ MeasurableSet.univ
  rw [D.all,event_all] at b
  rw [← b]
  exact marginal R

/-- The bound allows *arbitrary* reader effects. No reference-frame cost is included here. -/
theorem limit [NeZero d] [IsProbabilityMeasure μ] {L : ℝ} (h : available C μ)
    (b : C.source.budget L) (hi : L ≤ π/2) : C.source.information μ ≤ Clock.ceiling L :=
  (C.bound μ (necessary h) b hi).1

theorem separation [NeZero d] [IsProbabilityMeasure μ] (h : available C μ)
    (b : C.source.budget (3/2)) :
    C.source.information μ / log 2 + 0.06384 < Dial.clock.source.information Dial.law / log 2 :=
  (C.excluded μ (necessary h) b).2

theorem cannot_supply : ¬available Dial.clock Dial.law := by
  intro h
  have z := separation h ((Dial.full_cost _).mpr le_rfl)
  linarith

end
end RemoteTime
