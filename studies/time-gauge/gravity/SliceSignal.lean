import SliceSignalDecode
import SliceSignalEdge
import SliceMeterCount
import SliceNoiseBase

/-! # One classical shear calibration with two different operator realizations -/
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

open Quantum.TorusUnitary (Path)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.AntiWick.Infinite (neutral)
open Quantum.Motion (WaveBounds)
open Quantum.Osgood (UniformZero packetState)

/-- The corner in the translated multiplier also rules out any fixed
isometric compression of a bounded-generator path, on any larger Hilbert
space, as an exact realization of this particular *clipped* readout. -/
theorem no_bounded_compression {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (q : Launch u a j p T ε γ) (J : H →ₗᵢ[ℂ] F)
    (A : Path F) (h : ℝ) (Y : Op F) (t : ℝ) :
    ¬ display q =ᶠ[𝓝 t] (fun r => compress J (Slice.view A h Y r)) :=
  fun he => display_not_differentiable q t
    ((compress_deriv J (Slice.view_deriv A h Y t)).congr_of_eventuallyEq he).differentiableAt

theorem uniform (q : Launch u a j p T ε γ) :
    UniformZero atTop T (fun n t =>
      ‖fixed q (Shift.U t (Shift.packet n)) - (pointer u a γ j t : ℂ) •
        Shift.U t (Shift.packet n)‖) := by
  intro δ hδ
  filter_upwards [fixed_packet q (half_pos hδ)] with n hn t ht
  rw [abs_of_nonneg (norm_nonneg _)]
  exact (hn t ht).trans_lt (half_lt_self hδ)

/-- Exactly the same target on a common vacuum launch. The two limits use
different state spaces and different parameters. Agreement of calibrations
does not transport a metric realization from one space to the other. -/
theorem comparison (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (w : Window u a)
    (hb : WaveBounds u a) (β : Quantum.ScaleTT.Frame) (ρ : Quantum.TorusQuantum.Width) :
    (∀ t : ℝ, |t| ≤ T → Fits (segment_field b (segment q) x) (segment_block b (segment q) x)
      t (display q t)) ∧
    UniformZero atTop T (fun n t =>
      ‖fixed q (Shift.U t (Shift.packet n)) - (pointer u a γ j t : ℂ) •
        Shift.U t (Shift.packet n)‖) ∧
    UniformZero (𝓝[>] (0:ℝ)) T (fun h t =>
      let ψ := packetState β ρ w (q.segment.packet β ρ) h t
      ‖Quantum.Motion.Readout.meter a ρ j h ψ - (pointer u a γ j t : ℂ) • ψ‖) ∧
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (G : Pair.Field ↥neutral) (g : ℝ → X → Block ↥neutral),
      {t | |t| ≤ T ∧ Fits G g t (Slice.view (Quantum.Sharp.Free.path β ρ w h) h
        (Quantum.Motion.Readout.meter a ρ j h) t)}.Countable :=
  ⟨fun _ ht => display_fits q b x ht, uniform q,
    Quantum.Motion.Readout.strong q.segment w hb (q.segment.localized β ρ) j,
    meter_countable q w hb β ρ⟩

/-- Both branch signs and arbitrary starting scale. The same window
supports each of the five choices of launched shear, with an arbitrarily
small nonzero kick. -/
theorem examples (s : ℝ) (hc : c ≠ 0) :
    ∃ (u : Atlas s c) (a : ℝ) (_ : Window u a), WaveBounds u a ∧ Nonempty (Gauge u) ∧
      ∀ j : Fin 5, ∀ δ : ℝ, 0 < δ → ∃ (p T ε : ℝ) (γ : ℝ → Quantum.TorusAtlas.State)
        (q : Launch u a j p T ε γ), 0 < T ∧ p ≠ 0 ∧ |p| < δ ∧
        ∀ (b : Gauge u) (x : X),
          (∀ t : ℝ, |t| ≤ T →
            Fits (segment_field b (segment q) x) (segment_block b (segment q) x)
              t (combine q b x (ruler a j) t) ∧
            Fits (segment_field b (segment q) x) (segment_block b (segment q) x)
              t (display q t)) ∧
          ∀ r t : ℝ, |r| ≤ T → |t| ≤ T → r < t →
            combine q b x (ruler a j) r ≠ combine q b x (ruler a j) t := by
  obtain ⟨u⟩ := Quantum.TorusAtlas.atlas_exists s hc
  obtain ⟨a,w,hb⟩ := Quantum.Motion.valid_window u
  refine ⟨u,a,w,hb,Quantum.TorusAtlas.gauge_exists u,fun j δ hδ => ?_⟩
  obtain ⟨p,T,ε,γ,hp,q⟩ := Quantum.Motion.launch w j hδ
  exact ⟨p,T,ε,γ,q,q.duration,q.nonzero,hp,fun b x =>
    ⟨fun _ ht => ⟨combine_fits q b x _ ht,display_fits q b x ht⟩,
      fun _ _ hr ht => combine_ne q b x hr ht⟩⟩

#print axioms no_bounded_compression
#print axioms uniform
#print axioms comparison
#print axioms examples

end ADM.Slice.Signal
