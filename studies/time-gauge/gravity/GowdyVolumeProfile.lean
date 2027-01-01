import GowdyVolumeProfileResidual

/-! # Concentration with a varying tent preparation

The budget uses only the physical field grid and the evolution
parameters. The preparation widths may vary arbitrarily with size. -/
noncomputable section
namespace ADM.Gowdy.VolumeProfile
open Filter Set VolumeProp VolumePhase
open VolumeGraph VolumeRotor VolumeTrial VolumeVariance
open VolumeSites (Valid X waveBound forceBound)
open VolumeConcentration (centered_norm restrict_residual scaled_comm)
open VolumeInfluence (comm Rate growth)
open VolumeStrong (Budget Concentrates)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1050000
set_option maxRecDepth 3300

variable {N m : ℕ → ℕ} {δ η : ℕ → ℝ} {hbar : ℝ}
  [∀ n, NeZero (N n)] [∀ n, NeZero (m n)] (δ' η' : ℕ → ℝ)

local notation "D" => fun n => fixed (lattice (N n) (m n) (δ n) (η n) hbar)
local notation "V₀" => fun n => state (N n) (m n) (δ' n) (η' n) hbar
local notation "S₀" => fun n => (N n:ℝ)
local notation "A₀" => fun n => regulator (N n) (m n) (δ n) (η n) hbar
local notation "B₀" => fun n => VolumeMoving.physical (lattice (N n) (m n) (δ n) (η n) hbar)

theorem moving_concentrates
    (hb : Budget N (fun n => VolumeStrong.envelope (m n) (δ n) (η n) hbar)) :
    @Concentrates D (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      B₀ V₀ S₀ :=
  hb.concentrates fun n _ _ ht =>
    moving_residual (N := N n) (m := m n) (δ n) (η n) hbar (δ' n) (η' n) ht

theorem original_concentrates
    (hb : Budget N (fun n => VolumeConcentration.envelope (m n) (δ n) (η n) hbar)) :
    @Concentrates D (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      A₀ V₀ S₀ :=
  hb.concentrates fun n _ _ ht =>
    original_residual (N := N n) (m := m n) (δ n) (η n) hbar (δ' n) (η' n) ht

#print axioms moving_concentrates
#print axioms original_concentrates

end ADM.Gowdy.VolumeProfile
