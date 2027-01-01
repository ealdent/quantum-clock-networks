import SliceSignalRate

/-! # Reading a clipped sample of the calibrated metric history -/
noncomputable section
namespace ADM.Slice.Signal
open Filter Set Pair
open scoped Topology InnerProductSpace
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (reading signal scaleSquared scale_exact reading_exact
  initialSpeed line_eq spatial_eq)
open Quantum.Motion (Launch)
open Quantum.Motion.Readout (pointer speed speed_pos)
open Quantum.TorusModuli (basis matrix)
open TorusSpace (R eval avg avg_one)
open Fiber (clipped clipped_eq clipped_mem covSignal cov_cont cov_bound segment_field segment_block)
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1600000

variable {s c a T ε p r t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

open Shift (H realSymbol translated multiplier)
open scoped BoundedContinuousFunction

open MeasureTheory
open Quantum.Motion.Readout (decode decode_bound)

/-- The decoder from the neutral clock recovers the clipped history label
from the exact spectral value of this multiplication operator. -/
theorem decode_value (q : Launch u a j p T ε γ) (r : ℝ) :
    decode T (pointer u a γ j) (value u a T γ j r) = clipped T r := by
  have h := decode_bound q.segment (radius_pos q) q.clock q.segment.margin
    (abs_le.mpr (clipped_mem q.segment.time r)) (value u a T γ j r)
  rw [value,sub_self,abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right h
    (half_pos (speed_pos (radius_pos q) q.clock))))

theorem fixed_action (q : Launch u a j p T ε γ) (ψ : H) :
    ⇑(fixed q ψ) =ᵐ[volume] fun η => (value u a T γ j η : ℂ) * ψ η :=
  Shift.meter_ae _ _ _ _

/-- An exact support statement in the position representation. It concerns
a measurement of the fixed multiplier, independent of the unknown t. -/
theorem decode_packet (q : Launch u a j p T ε γ) (n : ℕ) (ht : |t| ≤ T) :
    ∀ᵐ η ∂(volume : Measure ℝ), Shift.U t (Shift.packet n) η ≠ 0 →
      |decode T (pointer u a γ j) (value u a T γ j η) - t| ≤ 1 / ((n:ℝ)+1) := by
  filter_upwards [Shift.U_supported (Shift.packet_supported n) t] with η hη hne
  have hi' : η ∈ Icc (0+t) (1 / ((n:ℝ)+1)+t) :=
    Classical.byContradiction fun he => hne (hη he)
  rw [decode_value q]
  have h₁ : t ≤ clipped T η :=
    le_trans (clipped_eq ht).symm.le (max_le_max le_rfl (min_le_min le_rfl
      (by simpa only [zero_add] using hi'.1)))
  have h₂ : clipped T η ≤ η := max_le
    ((abs_le.mp ht).1.trans (by simpa only [zero_add] using hi'.1)) (min_le_right _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact sub_le_iff_le_add.mpr (h₂.trans hi'.2)

/-- Quantitative stability for an approximate spectral value. The
tolerance may in particular be the width of a finite detector bin. -/
theorem decode_robust (q : Launch u a j p T ε γ) (n : ℕ) (ht : |t| ≤ T) :
    ∀ᵐ η ∂(volume : Measure ℝ), Shift.U t (Shift.packet n) η ≠ 0 → ∀ y : ℝ,
      |decode T (pointer u a γ j) y - t| ≤
        |y - value u a T γ j η| / (Quantum.Motion.Readout.speed u a j p / 2) + 1 / ((n:ℝ)+1) := by
  filter_upwards [decode_packet q n ht] with η hη hne y
  have hk := hη hne
  rw [decode_value q] at hk
  refine (abs_sub_le _ (clipped T η) _).trans (add_le_add ?_ hk)
  rw [le_div_iff₀ (half_pos (speed_pos (radius_pos q) q.clock)),mul_comm]
  exact decode_bound q.segment (radius_pos q) q.clock q.segment.margin
    (abs_le.mpr (clipped_mem q.segment.time η)) y

#print axioms decode_value
#print axioms fixed_action
#print axioms decode_packet
#print axioms decode_robust

end ADM.Slice.Signal
