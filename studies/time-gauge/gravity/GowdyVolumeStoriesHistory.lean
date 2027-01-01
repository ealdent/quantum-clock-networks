import GowdyVolumeStoriesTracks

/-! # Simultaneous refinement of all finite histories for both branches at maximal subtraction -/
noncomputable section
namespace ADM.Gowdy.VolumeStories
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory History VolumeProp VolumeChannel VolumeEntangled
open ArealFourier (tensor tensor_norm fourier)
open VolumeRotor (separation le_separation separation_le lattice)
open VolumeSequence (Matches)
open VolumeStrong (Budget Concentrates)
open VolumeFloor (primitive)
open VolumePhase (μ)
open VolumeGraph (Refines)
open scoped InnerProductSpace ENNReal
open VolumeConcentration (Calibration calibrate travel)
variable {N m : ℕ → ℕ} [∀ i, NeZero (N i)] [∀ i, NeZero (m i)]
  {δ η : ℕ → ℝ} {hbar H D R : ℝ} {φ ψ : ℕ → ℕ} {g l u : ℝ → ℝ}
  (h : VolumePairRef.Limit N m δ η hbar H D R φ g l u)
local notation "d₁" => (primitive l - primitive g)
local notation "d₂" => (primitive u - primitive g)
local notation "A₀" => fun i => lattice (N (φ i)) (m (φ i)) (δ (φ i)) (η (φ i)) hbar
local notation "D₀" => fun i => VolumeGraph.fixed (A₀ i)
local notation "V₀" => fun i => VolumeTrial.state (N (φ i)) (m (φ i)) (δ (φ i)) (η (φ i)) hbar
local notation "W₀" => fun i => VolumeNarrow.state (N (φ i)) (m (φ i)) (δ (φ i)) (η (φ i)) hbar R
local notation "S₀" => fun i => (N (φ i):ℝ)
local notation "P₀" => fun i => VolumeMoving.physical (A₀ i)
local notation "C₀" => fun i => VolumeMovFloor.rotorCut (N (φ i)) (m (φ i)) (δ (φ i)) (η (φ i)) hbar
local notation "Q₀" => fun i => VolumeSubtract.Cut.model (C₀ i)
local notation "Ag" => fun i => inferInstanceAs (NormedAddCommGroup (D₀ i))
local notation "Ip" => fun i => inferInstanceAs (InnerProductSpace ℂ (D₀ i))
local notation "Cp" => fun i => inferInstanceAs (CompleteSpace (D₀ i))


variable (hN : Tendsto N atTop atTop) (hφ : StrictMono φ) (hb : Budget N (fun n => VolumeStrong.envelope (m n) (δ n) (η n) hbar))

include h hN hφ hb

theorem low_tracks {I : Set ℝ} (hi : IsCompact I) :
    @TracksOn D₀ Ag Ip Cp Q₀ V₀ S₀ d₁ I :=
  @VolumeCutTrack.tracksOn D₀ Ag Ip Cp P₀ V₀ S₀ C₀ (primitive l) (primitive g) I
    (low_raw h hN hφ hb hi) (fun _ => VolumeTrial.state_norm _ _ _ _ _)
    (tendsto_natCast_atTop_atTop.comp (hN.comp hφ.tendsto_atTop)) (correction h) hi

theorem low_history :
    @Matches D₀ Ag Ip Cp Q₀ V₀ S₀ d₁ :=
  VolumeSequence.matches_of_compact (fun _ hi => low_tracks h hN hφ hb hi)
    (fun _ => VolumeTrial.state_norm _ _ _ _ _)

theorem high_tracks {I : Set ℝ} (hi : IsCompact I) :
    @TracksOn D₀ Ag Ip Cp Q₀ W₀ S₀ d₂ I :=
  @VolumeCutTrack.tracksOn D₀ Ag Ip Cp P₀ W₀ S₀ C₀ (primitive u) (primitive g) I
    (high_raw h hN hφ hb hi) (fun _ => VolumeNarrow.state_norm _ _ _ _ _ _)
    (tendsto_natCast_atTop_atTop.comp (hN.comp hφ.tendsto_atTop)) (correction h) hi

theorem high_history :
    @Matches D₀ Ag Ip Cp Q₀ W₀ S₀ d₂ :=
  VolumeSequence.matches_of_compact (fun _ hi => high_tracks h hN hφ hb hi)
    (fun _ => VolumeNarrow.state_norm _ _ _ _ _ _)

#print axioms low_tracks
#print axioms low_history
#print axioms high_tracks
#print axioms high_history

end ADM.Gowdy.VolumeStories
