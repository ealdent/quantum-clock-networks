import GowdyVolumeMaxTrackBase

/-! # All finite histories at maximal subtraction without passing to subsequences -/
noncomputable section
namespace ADM.Gowdy.VolumeMaxTrack
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set VolumeProp VolumeSequence VolumeStrong VolumeChannel
open VolumeRotor VolumeTrial VolumeAdditive VolumeRejoin
variable {N : ℕ → ℕ} [∀ i, NeZero (N i)] (m : ℕ) [NeZero m] (δ η hbar : ℝ)
local notation "D₀" => fun i => VolumeGraph.fixed (lattice (N i) m δ η hbar)
local notation "v₀" => fun i => state (N i) m δ η hbar
local notation "s₀" => fun i => (N i:ℝ)
local notation "A₀" => fun i => regulator (N i) m δ η hbar
local notation "B₀" => fun i => VolumeMoving.physical (lattice (N i) m δ η hbar)
local notation "L₀" => fun i => VolumeSubtract.rotorCut (N i) m δ η hbar
local notation "M₀" => fun i => VolumeMovFloor.rotorCut (N i) m δ η hbar
local notation "f₀" => action (physical m δ η hbar)
local notation "g₀" => action (movingPhysical m δ η hbar)
local notation "d₀" => action (VolumeSize.original m δ η hbar)
local notation "e₀" => action (VolumeSize.shifted m δ η hbar)
local notation "Ag" => fun i => inferInstanceAs (NormedAddCommGroup (D₀ i))
local notation "Ip" => fun i => inferInstanceAs (InnerProductSpace ℂ (D₀ i))
local notation "Cp" => fun i => inferInstanceAs (CompleteSpace (D₀ i))


theorem original_packet (hN : Tendsto N atTop atTop) {I : Set ℝ} (hi : IsCompact I) :
    @TracksOn D₀ Ag Ip Cp (fun i => (L₀ i).model) v₀ s₀ (d₀ - f₀) I :=
  @VolumeCutTrack.tracksOn D₀ Ag Ip Cp A₀ v₀ s₀ L₀ d₀ f₀ I (VolumeStrong.original_tracks m δ η hbar hN hi)
    (fun i => state_norm (N i) m δ η hbar) (tendsto_natCast_atTop_atTop.comp hN)
    (original_limit m δ η hbar hN) hi

theorem original_history (hN : Tendsto N atTop atTop) :
    @Matches D₀ Ag Ip Cp (fun i => (L₀ i).model) v₀ s₀ (d₀ - f₀) :=
  matches_of_compact (fun _ hi => original_packet m δ η hbar hN hi)
    (fun i => state_norm (N i) m δ η hbar)

theorem moving_packet (hN : Tendsto N atTop atTop) {I : Set ℝ} (hi : IsCompact I) :
    @TracksOn D₀ Ag Ip Cp (fun i => (M₀ i).model) v₀ s₀ (e₀ - g₀) I :=
  @VolumeCutTrack.tracksOn D₀ Ag Ip Cp B₀ v₀ s₀ M₀ e₀ g₀ I (VolumeStrong.moving_tracks m δ η hbar hN hi)
    (fun i => state_norm (N i) m δ η hbar) (tendsto_natCast_atTop_atTop.comp hN)
    (moving_limit m δ η hbar hN) hi

theorem moving_history (hN : Tendsto N atTop atTop) :
    @Matches D₀ Ag Ip Cp (fun i => (M₀ i).model) v₀ s₀ (e₀ - g₀) :=
  matches_of_compact (fun _ hi => moving_packet m δ η hbar hN hi)
    (fun i => state_norm (N i) m δ η hbar)

#print axioms original_packet
#print axioms original_history
#print axioms moving_packet
#print axioms moving_history

end ADM.Gowdy.VolumeMaxTrack
