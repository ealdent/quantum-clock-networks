import RadiationPacket
import RadiationSectors
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
Observable readings, two checks on what the result does not say, and the
principal dependency audit for the radiative study.
-/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Radiation.Example

open Orbit Spectral

variable {n : ℕ}

/-- One orthonormal family, independent of which sample was prepared. -/
def reading (n : ℕ) (m : ℤ) := P (tick n m) (packet n)

theorem orthonormal_readings (hn : 0 < n) : Orthonormal ℂ (reading n) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [reading, reading, clock_samples hn]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem readings_total (hn : 0 < n) (ψ : Space) (hψ : ‖ψ‖ = 1) :
    Summable (fun m : ℤ => ‖⟪reading n m, ψ⟫_ℂ‖^2) ∧
    (∑' m : ℤ, ‖⟪reading n m, ψ⟫_ℂ‖^2) ≤ 1 := by
  have ho := orthonormal_readings hn
  exact ⟨ho.inner_products_summable ψ, by simpa [hψ] using ho.tsum_inner_products_le ψ⟩

/-- Integer time shifts advance the same orthonormal family. -/
theorem advance (n : ℕ) (i j : ℤ) : P (tick n i) (reading n j) = reading n (i+j) := by
  unfold reading P
  rw [← U_add]
  congr 2
  unfold tick
  push_cast
  ring

/-- A probability mixture of any scalar free times cannot improve the
fixed fiber projection's false-positive probability. -/
theorem mixed_free_click (hn : 0 < n) {m : ℤ} (hm : m ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ s, click (n := n) m (auxiliary s) ∂μ) = 1 / n := by
  simp_rw [auxiliary_click hn hm]
  simp

/-- The same conclusion as an inequality for the rank-one reading itself. -/
theorem mixed_reading (hn : 0 < n) {m : ℤ} (hm : m ≠ 0)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ s, ‖⟪reading n m, A s (packet n)⟫_ℂ‖^2 ∂μ) ≤ 1 / n := by
  have hc : Continuous fun s => ‖⟪reading n m, A s (packet n)⟫_ℂ‖^2 :=
    (continuous_const.inner (continuous_A (packet n))).norm.pow 2
  have hi : Integrable (fun s => ‖⟪reading n m, A s (packet n)⟫_ℂ‖^2) μ := by
    refine (integrable_const (μ := μ) (1 / (n:ℝ))).mono' hc.aestronglyMeasurable ?_
    refine ae_of_all _ fun s => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact clock_rejects_free hn hm s
  exact (integral_mono hi (integrable_const (1 / (n:ℝ))) (clock_rejects_free hn hm)).trans_eq
    (by simp)

/-- Every energy-bin probability agrees at all times. A phase-sensitive
observable is essential for distinguishing these two dynamics. -/
theorem energy_bins_blind (ψ : Space) (t s : ℝ) (S : Set ℝ) :
    (∫ k in S, ‖P t ψ k‖^2 ∂dk) = ∫ k in S, ‖A s ψ k‖^2 ∂dk := by
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [U_ae H_measurable t ψ,
    U_ae (measurable_id : Measurable (id : ℝ → ℝ)) s ψ] with k h1 h2
  simp only [P, A, h1, h2, norm_mul, norm_phase, one_mul]

/-- Contrast with a hypothetical two-point spectrum. The secant gives
an exact scalar rescaling modulo one common phase for all times. -/
theorem two_lines (a b : ℝ) (hab : a ≠ b) :
    ∃ r : ℝ, ∀ t : ℝ, ∃ z : ℂ, ‖z‖ = 1 ∧
      ∀ k ∈ ({a,b} : Set ℝ), phase (t * H k) = z * phase (r*t*k) := by
  let r := (H b - H a) / (b - a)
  have he : r * (b - a) = H b - H a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)
  refine ⟨r, fun t => ⟨phase (t * (H a - r*a)), norm_phase _, ?_⟩⟩
  intro k hk
  rw [← phase_add]
  congr 1
  simp only [mem_insert_iff, mem_singleton_iff] at hk
  rcases hk with rfl | rfl
  · ring
  · linarith only [congrArg (fun u : ℝ => t*u) he]

end Radiation.Example

#print axioms Radiation.Example.orthonormal_readings
#print axioms Radiation.Example.readings_total
#print axioms Radiation.Example.advance
#print axioms Radiation.Example.mixed_free_click
#print axioms Radiation.Example.mixed_reading
#print axioms Radiation.Example.energy_bins_blind
#print axioms Radiation.Example.two_lines
