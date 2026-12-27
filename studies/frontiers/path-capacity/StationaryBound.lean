import Frontiers.path_capacity.extensions.AngleCeiling
import Frontiers.path_capacity.extensions.EntropyEnvelope
import Frontiers.path_capacity.extensions.ArcLength

/-! Exact upper envelope for a stationary mean in the full short-window regime. -/
namespace PathClock.Clock
open Real Matrix Finset SignalInfo SignalRead PathMoments MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} (C : Clock d)

open PathQubit
def width (L : ℝ) := 4*(L/π)^2
def ceiling (L : ℝ) := ent (width L)

theorem width_in {L : ℝ} (a : 0 ≤ L) (b : L ≤ π/2) : width L ∈ Set.Icc (0:ℝ) 1 := by
  have k := div_nonneg a pi_pos.le
  have q : L/π ≤ 1/2 := (div_le_iff₀ pi_pos).mpr (by linarith)
  exact ⟨by unfold width;positivity,by unfold width;nlinarith⟩

theorem increasing {u v : ℝ} (a : 0 ≤ u) (b : v ≤ π/2) (k : u < v) :
    ceiling u < ceiling v := by
  apply ent_strict (width_in a (k.le.trans b)) (width_in (a.trans k.le) b)
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (div_lt_div_of_pos_right k pi_pos) (div_nonneg a pi_pos.le)
      (by decide : 2 ≠ 0)) (by norm_num)

variable [NeZero d] (μ : Measure Interval) [IsProbabilityMeasure μ] {L : ℝ}

/-- Saturation of the bound at a positive budget uses the full path
and allows exactly two occupied energies, ignoring multiplicities. -/
theorem bound (h : C.quiet (C.source.average μ)) (b : C.source.budget L) (hi : L ≤ π/2) :
    C.source.information μ ≤ ceiling L ∧
    (0 < L → C.source.information μ = ceiling L → C.spread = L ∧ C.active.card = 2) := by
  have m := (C.length_iff _).mp b
  have u : 0 ≤ C.spread := Real.sqrt_nonneg _
  obtain ⟨n,A,k⟩ := C.common μ h
  have e := ClockStationary.sharp k C.mass_pos C.mass_sum (by rw [C.square];rfl)
    (width_in u (m.trans hi))
  rw [C.classical_value μ h]
  change (∑ i, negMulLog (C.mass i)) ≤ ceiling C.spread ∧
    (0 < width C.spread → (∑ i, negMulLog (C.mass i)) = ceiling C.spread →
      Fintype.card C.active = 2) at e
  rcases m.eq_or_lt with rfl|t
  · refine ⟨e.1,fun p w => ⟨rfl,?_⟩⟩
    simpa using e.2 (by unfold width;positivity) w
  have strict := e.1.trans_lt (increasing u hi t)
  exact ⟨strict.le,fun _ z => (strict.ne z).elim⟩

end
end PathClock.Clock
