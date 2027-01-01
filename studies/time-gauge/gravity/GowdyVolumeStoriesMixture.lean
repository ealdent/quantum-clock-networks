import GowdyVolumeStoriesHistory

/-! # Two distinct trajectories produce a classical mixture for all fixed clock histories -/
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

open VolumeSequence (run accept Test encode)
open ArealWindow (law)
variable (hH : 0 < H) (hD : 0 < D)
include hH hD

theorem orthogonal :
    Tendsto (fun i => ⟪V₀ i, W₀ i⟫_ℂ) atTop (𝓝 0) := by
  refine @VolumeBranch.orthogonal D₀ Ag Ip Cp Q₀ V₀ W₀ S₀ d₁ d₂ (low_history h hN hφ hb) (high_history h hN hφ hb)
    (fun _ => VolumeTrial.state_norm _ _ _ _ _)
    (fun _ => VolumeNarrow.state_norm _ _ _ _ _ _) ?_
  intro he
  have hg := corrected_gap h (t := H) (abs_of_pos hH).le
  rw [he,sub_self,abs_zero,abs_of_pos hH] at hg
  exact (mul_pos hD hH).not_ge hg

theorem incoherent (a b : List Test) (p q : Weyl.H) :
    Tendsto (fun i => ⟪run (Q₀ i) a (encode (S₀ i) (V₀ i) p),
      run (Q₀ i) b (encode (S₀ i) (W₀ i) q)⟫_ℂ) atTop (𝓝 0) :=
  VolumeBranch.cross (low_history h hN hφ hb) (high_history h hN hφ hb)
    (fun _ => VolumeTrial.state_norm _ _ _ _ _) (fun _ => VolumeNarrow.state_norm _ _ _ _ _ _)
    (orthogonal h hN hφ hb hH hD) a b p q

theorem mixture (α β : ℂ) (p q : Weyl.H) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (ha : ‖α‖^2 + ‖β‖^2 = 1) (es : List Test) :
    Tendsto (fun i => ‖run (Q₀ i) es
      (VolumeBranch.normalized (S₀ i) (V₀ i) (W₀ i) α β p q)‖^2) atTop
      (𝓝 (‖α‖^2 * (law p (accept d₁ es)).toReal + ‖β‖^2 * (law q (accept d₂ es)).toReal)) :=
  VolumeBranch.unit_probability (low_history h hN hφ hb) (high_history h hN hφ hb)
    (fun _ => VolumeTrial.state_norm _ _ _ _ _) (fun _ => VolumeNarrow.state_norm _ _ _ _ _ _)
    (orthogonal h hN hφ hb hH hD) α β p q hp hq ha es

#print axioms orthogonal
#print axioms incoherent
#print axioms mixture

end ADM.Gowdy.VolumeStories
