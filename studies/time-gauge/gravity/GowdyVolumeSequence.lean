import GowdyVolumeSequenceOverlap
import GowdyVolumeStrong

/-! # Clock histories on both spatial limits and the jointly refined coherent sector -/
noncomputable section
namespace ADM.Gowdy.VolumeSequence
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

section Fixed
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


theorem original_matches (hN : Tendsto N atTop atTop) :
    @Matches D (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      A₀ V₀ S₀ d₁ :=
  matches_of_compact (fun _ hi => VolumeStrong.original_tracks m δ η hbar hN hi)
    (fun n => state_norm (N n) m δ η hbar)

theorem moving_matches (hN : Tendsto N atTop atTop) :
    @Matches D (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      B₀ V₀ S₀ d₂ :=
  matches_of_compact (fun _ hi => VolumeStrong.moving_tracks m δ η hbar hN hi)
    (fun n => state_norm (N n) m δ η hbar)

end Fixed
section Refinement
open VolumeChannel
open VolumeKernel (Kernel)
open VolumeConcentration (Coherent)
open VolumeRotor (regulator)
open VolumeTrial (state state_norm)

variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
  {φ : ℕ → ℕ} {F : VolumeSharp.Plane → ℝ} {K : Kernel} {f g d : ℝ → ℝ}

theorem coherent_matches (hc : Coherent N m δ η hbar φ F K f g d) :
    @Matches (fun n => VolumeGraph.fixed (VolumeRotor.lattice (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar))
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun n => regulator (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
      (fun n => state (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
      (fun n => (N (φ n):ℝ)) d :=
  matches_of_compact (fun _ hi => VolumeChannel.coherent hc hi)
    (fun n => state_norm (N (φ n)) (m (φ n)) (δ (φ n)) (η (φ n)) hbar)
end Refinement

#print axioms original_matches
#print axioms moving_matches
#print axioms coherent_matches

end ADM.Gowdy.VolumeSequence
