import GowdyVolumeStrongFixed
import GowdyVolumeStrongArrival

/-! # Both quantum clocks on the whole sequence of spatial refinements -/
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

open VolumeConcentration (travel Calibration)
open History ArealWindow
open ArealFourier (tensor)
open VolumeCrossing

theorem both_calibrated : Calibration (travel d₁) ∧ Calibration (travel d₂) := by
  have hh := limits m δ η hbar (N := fun n : ℕ => n+1) (tendsto_add_atTop_nat 1)
  let W : ℕ → Type := fun n : ℕ => VolumeGraph.fixed (lattice (n+1) m δ η hbar)
  let g := fun n => state (n+1) m δ η hbar
  let s := fun n => ((n+1:ℕ):ℝ)
  exact ⟨@calibrated W (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun n => regulator (n+1) m δ η hbar) g s d₁ hh.1,
    @calibrated W (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun n => VolumeMoving.physical (lattice (n+1) m δ η hbar)) g s d₂ hh.2⟩

theorem both_crossings (hN : Tendsto N atTop atTop) (hi : IsCompact I)
    (f : Weyl.H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b ∈ I, ∀ c : ℝ,
      |((crossing (A₀ n) c).μ (shift (N n) (tensor f (V₀ n))) (Iio b)).toReal -
        (law (Weyl.fourier f) (arrival d₁ c ⁻¹' Iio b)).toReal| < ε ∧
      |((crossing (B₀ n) c).μ (shift (N n) (tensor f (V₀ n))) (Iio b)).toReal -
        (law (Weyl.fourier f) (arrival d₂ c ⁻¹' Iio b)).toReal| < ε := by
  have h := both_calibrated m δ η hbar
  have hv := fun n => state_norm (N n) m δ η hbar
  filter_upwards [crossings (original_tracks m δ η hbar hN hi) hv h.1 f hε,
    crossings (moving_tracks m δ η hbar hN hi) hv h.2 f hε] with n hn hn' b hb c
  exact ⟨hn b hb c,hn' b hb c⟩

#print axioms both_calibrated
#print axioms both_crossings

end ADM.Gowdy.VolumeStrong
