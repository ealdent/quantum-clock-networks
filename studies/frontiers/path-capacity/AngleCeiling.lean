import Frontiers.path_capacity.extensions.CommonDates
import Frontiers.path_capacity.extensions.FixedSeparation

/-! A stationary mean precludes the fixed three-date signal at its own length, allowing arbitrary finite spectra and Borel distributions. -/
namespace PathClock.Clock
open Real Matrix Finset SignalInfo SignalRead PathMoments MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} [NeZero d] (C : Clock d)

variable (μ : Measure Interval) [IsProbabilityMeasure μ]

/-- Bound at every length, sharp at a right angle. -/
theorem quadratic (h : C.H * C.source.average μ = C.source.average μ * C.H) :
    C.source.information μ ≤ log 2 - 1/2 + 2*(C.spread/π)^2 ∧
    (C.source.information μ = log 2 - 1/2 + 2*(C.spread/π)^2 → C.active.card = 2) := by
  have q := (C.quiet_iff _).mpr h
  obtain ⟨n,A,k⟩ := C.common μ q
  have e := ClockStationary.entropy k C.mass_pos C.mass_sum
  rw [C.classical_value μ q,← C.square]
  simpa only [Fintype.card_coe] using e

theorem right_limit (h : C.quiet (C.source.average μ)) (b : C.source.budget (π/2)) :
    C.source.information μ ≤ log 2 ∧
    (C.source.information μ = log 2 → C.spread = π/2 ∧ C.active.card = 2 ∧
      ∀ i, C.mass i = 1/2) := by
  have z := (C.length_iff _).mp b
  have y : 0 ≤ C.spread := Real.sqrt_nonneg _
  have k : C.spread / π ≤ 1/2 := (div_le_iff₀ pi_pos).mpr (by linarith)
  have l : 0 ≤ C.spread / π := div_nonneg y pi_pos.le
  obtain ⟨n,A,u⟩ := C.common μ h
  have m := ClockStationary.one_bit u C.mass_pos C.mass_sum
    (by rw [C.square]; nlinarith)
  rw [C.classical_value μ h]
  refine ⟨m.1,fun e => ?_⟩
  obtain ⟨t,r,v⟩ := m.2 e
  rw [C.square] at t
  have o : C.spread/π = 1/2 := by nlinarith
  rw [div_eq_iff pi_ne_zero] at o
  exact ⟨by linarith,by simpa using r,v⟩

/-- There is a macroscopic separation in bits at the actual budget
of the three-date example, even with arbitrarily many energy levels. -/
theorem excluded (h : C.quiet (C.source.average μ)) (b : C.source.budget (3/2)) :
    C.source.information μ / log 2 < 0.93645 ∧
    C.source.information μ / log 2 + 0.06384 < Dial.clock.source.information Dial.law / log 2 := by
  have z := (C.length_iff _).mp b
  have u : C.spread/π ≤ 1.5/3.141592 :=
    (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_d6])
  have y : 0 ≤ C.spread/π := div_nonneg (Real.sqrt_nonneg _) pi_pos.le
  have m := pow_le_pow_left₀ y u 2
  have q : C.source.information μ / log 2 < 0.93645 := by
    rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    linarith only [m,(C.quadratic μ ((C.quiet_iff _).mp h)).1,PathCode.two_log.2]
  exact ⟨q,by linarith [Dial.interval.1]⟩

end
end PathClock.Clock
