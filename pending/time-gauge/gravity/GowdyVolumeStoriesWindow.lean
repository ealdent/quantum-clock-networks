import GowdyVolumeStoriesProduct
import GowdyVolumeStoriesTracks

/-! # The same momentum envelope works throughout any time window away from launch -/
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

theorem on_window {a : ℝ} (ha : 0 < a) (hD : 0 < D) {t : ℕ → ℝ}
    (ht : ∀ i, a ≤ |t i| ∧ |t i| ≤ H)
    {α β : ℂ} (hα : α ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, TestAll (P₀ i) (V₀ i) (W₀ i) (S₀ i) (t i) α β (packet (D*a) 0) ε := by
  have hm (i : ℕ) : t i ∈ Icc (-H) H := abs_le.mp (ht i).2
  have hl := low_raw h hN hφ hb isCompact_Icc t hm
  have hu := high_raw h hN hφ hb isCompact_Icc t hm
  exact @all_cuts D₀ Ag Ip Cp P₀ V₀ W₀ S₀ t (primitive l ∘ t) (primitive u ∘ t)
    (fun _ => VolumeTrial.state_norm _ _ _ _ _) (fun _ => VolumeNarrow.state_norm _ _ _ _ _ _)
    hl hu (D*a) (mul_pos hD ha)
    (fun i => (mul_le_mul_of_nonneg_left (ht i).1 hD.le).trans (displacement h (ht i).2))
    α β hα ε hε

#print axioms on_window

end ADM.Gowdy.VolumeStories
