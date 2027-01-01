import GowdyVolumeStrongBudget

/-! # Full sequence tracking for either field chart without an energy cutoff on the scalar packet -/
noncomputable section
namespace ADM.Gowdy.VolumeStrong
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumePhase VolumeChannel
open Weyl (phase)
open scoped InnerProductSpace
open VolumeRotor VolumeTrial VolumeSize
variable {N : ℕ → ℕ} [∀ n, NeZero (N n)] (m : ℕ) [NeZero m] (δ η hbar : ℝ)
local notation "D" => fun n => VolumeGraph.fixed (lattice (N n) m δ η hbar)
local notation "V₀" => fun n => state (N n) m δ η hbar
local notation "S₀" => fun n => (N n:ℝ)
local notation "A₀" => fun n => regulator (N n) m δ η hbar
local notation "B₀" => fun n => VolumeMoving.physical (lattice (N n) m δ η hbar)
local notation "d₁" => VolumeAdditive.action (original m δ η hbar)
local notation "d₂" => VolumeAdditive.action (shifted m δ η hbar)
variable {I : Set ℝ}

theorem original_tracks (hN : Tendsto N atTop atTop) (hi : IsCompact I) :
    @TracksOn D (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      A₀ V₀ S₀ d₁ I := by
  have hc := original_concentrates (N := N) (m := fun _ => m) (δ := fun _ => δ)
    (η := fun _ => η) (hbar := hbar) (Budget.fixed hN _)
  exact tracks (fun n => state_norm (N n) m δ η hbar)
    (tendsto_natCast_atTop_atTop.comp hN) hc (near m δ η hbar).action_continuous
    (limits m δ η hbar hN).1 hi

theorem moving_tracks (hN : Tendsto N atTop atTop) (hi : IsCompact I) :
    @TracksOn D (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      B₀ V₀ S₀ d₂ I := by
  have hc := moving_concentrates (N := N) (m := fun _ => m) (δ := fun _ => δ)
    (η := fun _ => η) (hbar := hbar) (Budget.fixed hN _)
  exact tracks (fun n => state_norm (N n) m δ η hbar)
    (tendsto_natCast_atTop_atTop.comp hN) hc (movingNear m δ η hbar).action_continuous
    (limits m δ η hbar hN).2 hi

#print axioms original_tracks
#print axioms moving_tracks

end ADM.Gowdy.VolumeStrong
