import SliceSignalRatio

/-! # The actual component family and one universal packet sequence -/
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

open Shift (packet)

/-- For each pair of different times some individual spatial component
separates them, both as a scalar reading and as a physical operator. -/
theorem component_ne (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (hr : |r| ≤ T) (ht : |t| ≤ T) (hrt : r < t) :
    ∃ i k : I, covSignal b γ T x (some i) (some k) r ≠ covSignal b γ T x (some i) (some k) t ∧
      ∀ y : X, segment_block b (segment q) x r y (some i) (some k) ≠
        segment_block b (segment q) x t y (some i) (some k) := by
  have he : ∃ i k : I, covSignal b γ T x (some i) (some k) r ≠
      covSignal b γ T x (some i) (some k) t := by
    by_contra! h
    exact (mix_strict q b x hr ht hrt).ne (by simp only [mix,h])
  obtain ⟨i,k,hik⟩ := he
  refine ⟨i,k,hik,fun y => ?_⟩
  rw [Fiber.segment_metric_entry,Fiber.segment_metric_entry]
  exact Shift.view_ne _ _ _ (r:=0) (by simpa only [zero_add] using hik)

theorem component_fits (q : Launch u a j p T ε γ) (b : Gauge u) (x y : X)
    (i k : TiltIndex) (ht : |t| ≤ T) :
    Fits (segment_field b (segment q) x) (segment_block b (segment q) x) t
      (segment_block b (segment q) x t y i k) := by
  rw [Fiber.segment_metric_entry]
  exact Fiber.segment_fits_metric b (segment q) x i k ht

/-- One threshold for every spacetime component, the whole time window
and every spatial label of this operator block. -/
theorem component_packet (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ i k : TiltIndex, ∀ t : ℝ, |t| ≤ T → ∀ y : X,
      ‖segment_block b (segment q) x t y i k (packet n) -
        (covSignal b γ T x i k t : ℂ) • packet n‖ ≤ δ := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
  filter_upwards [Shift.packet_uniform (covSignal b γ T x i k) (cov_cont b (segment q) x i k)
    (cov_bound b (segment q) x i k) (isCompact_Icc (a := -T) (b := T)) hδ] with n hn t ht y
  rw [Fiber.segment_metric_entry]
  exact hn t (abs_le.mp ht)

theorem combine_packet (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (C : Tensor ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖combine q b x C t (packet n) - (mix b γ T x C t : ℂ) • packet n‖ ≤ δ :=
  (Shift.packet_uniform (mix b γ T x C) (mix_cont q b x C) (mix_bound q b x C)
    (isCompact_Icc (a := -T) (b := T)) hδ).mono fun _ hn t ht => hn t (abs_le.mp ht)

theorem display_packet (q : Launch u a j p T ε γ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖display q t (packet n) - (pointer u a γ j t : ℂ) • packet n‖ ≤ δ := by
  filter_upwards [Shift.packet_uniform _ (value_cont q) (value_bound q)
    (isCompact_Icc (a := -T) (b := T)) hδ] with n hn t ht
  rw [← value_at ht]
  exact hn t (abs_le.mp ht)

/-- The same calibration on the evolved state, with a fixed detector. -/
def fixed (q : Launch u a j p T ε γ) : Op H :=
  Shift.meter (value u a T γ j) (value_cont q) (value_bound q)

theorem fixed_self (q : Launch u a j p T ε γ) : IsSelfAdjoint (fixed q) :=
  Shift.meter_selfAdjoint _ _ _

theorem fixed_view (q : Launch u a j p T ε γ) (t : ℝ) :
    Shift.unitary (-t) * fixed q * Shift.unitary t = display q t := rfl

theorem fixed_packet (q : Launch u a j p T ε γ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖fixed q (Shift.U t (packet n)) -
        (pointer u a γ j t : ℂ) • Shift.U t (packet n)‖ ≤ δ := by
  filter_upwards [Shift.meter_uniform _ (value_cont q) (value_bound q)
    (isCompact_Icc (a := -T) (b := T)) hδ] with n hn t ht
  rw [← value_at ht]
  exact hn t (abs_le.mp ht)

#print axioms component_ne
#print axioms component_fits
#print axioms component_packet
#print axioms combine_packet
#print axioms display_packet
#print axioms fixed_packet

end ADM.Slice.Signal
