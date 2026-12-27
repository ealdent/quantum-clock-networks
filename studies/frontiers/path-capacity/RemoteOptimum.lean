import Frontiers.path_capacity.extensions.ShellReader

/-! Stationary remote preparation, with all outcomes retained. The optimal reader is allowed to be phase sensitive. -/
namespace RemoteTime
open PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {J : Type} [Fintype J] [DecidableEq J]

variable {C : Clock d} {μ : Measure Interval} [IsProbabilityMeasure μ]

theorem possible (h : C.quiet (C.source.average μ)) :
    supplies (source C) (detector C μ h) μ :=
  fun s _ => resolve C μ s

/-- No choice of auxiliary dimension, energies, mixed state or POVM
enlarges the class obtained with this single-shell purification. -/
theorem criterion : available C μ ↔ C.H * C.source.average μ = C.source.average μ * C.H := by
  rw [← C.quiet_iff]
  exact ⟨necessary,fun h => ⟨C.active,inferInstance,inferInstance,source C,
    detector C μ h,possible h⟩⟩

theorem exact_criterion : available C μ ↔ screen C μ Set.univ = 1 := by
  constructor
  · exact fun h => complete C μ (necessary h)
  intro h
  have m := resolve C μ Set.univ
  rw [h,event_all] at m
  apply criterion.mpr
  apply (C.quiet_iff _).mp
  rw [← m]
  exact marginal (source C)

theorem equality [NeZero d] {L : ℝ} (lo : 0 < L) (hi : L ≤ π/2) :
    available C μ ∧ C.source.budget L ∧ C.source.information μ = Clock.ceiling L ↔
    C.resonant L ∧ μ = balanced := by
  rw [criterion,← C.quiet_iff]
  exact C.equality μ lo hi

theorem maximum {L : ℝ} (lo : 0 ≤ L) (hi : L ≤ π/2) :
    available (Clock.pairClock L) balanced ∧
    (Clock.pairClock L).source.budget L ∧
    (Clock.pairClock L).source.information balanced = Clock.ceiling L ∧
    ∀ (n : ℕ) [NeZero n] (B : Clock n) (ν : Measure Interval) [IsProbabilityMeasure ν],
      available B ν → B.source.budget L → B.source.information ν ≤ Clock.ceiling L := by
  have t := Clock.optimum L lo hi
  rw [criterion,← Clock.quiet_iff]
  exact ⟨t.1,t.2.1,t.2.2.1,fun _ _ _ _ _ h b => limit h b hi⟩

end
end RemoteTime
