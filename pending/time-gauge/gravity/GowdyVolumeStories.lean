import GowdyVolumeStoriesBand
import GowdyVolumeStoriesMixture
import GowdyVolumeConcentration

/-! # One explicit refining sequence with uniform entanglement and joint limiting clock histories -/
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

open VolumeConcentration (standard diagonal sites)
def steps (n : ℕ) : ℝ := ((n:ℝ)+2)⁻¹
def levels (n : ℕ) : ℕ := (n+2)^2
def bound (hbar : ℝ) (n : ℕ) : ℝ :=
  VolumeStrong.envelope (levels n) (steps n) (steps n) hbar n
def count (hbar : ℝ) : ℕ → ℕ := sites (bound hbar)

instance levels_ne (n : ℕ) : NeZero (levels n) := ⟨by unfold levels; positivity⟩
instance count_ne (hbar : ℝ) (n : ℕ) : NeZero (count hbar n) :=
  VolumeConcentration.sites_ne _ _

theorem refine {hbar : ℝ} (hp : hbar ≠ 0) :
    Refines atTop (count hbar) levels steps (fun _ => hbar) (fun _ => 0) :=
  standard (bound hbar) hp

theorem controlled (hbar : ℝ) :
    Budget (count hbar) (fun n => VolumeStrong.envelope (levels n) (steps n) (steps n) hbar) :=
  Budget.growing tendsto_natCast_atTop_atTop
    (diagonal (b := bound hbar) (B := bound hbar) fun _ => le_rfl)

theorem simultaneous {hbar H D : ℝ} (hp : hbar ≠ 0) (hH : 0 < H) (hD : 0 < D) :
    ∃ R : ℝ, 1 ≤ R ∧ Stable (count hbar) levels steps steps hbar H D R ∧
      ∃ (φ : ℕ → ℕ) (g l u : ℝ → ℝ), StrictMono φ ∧
        VolumePairRef.Limit (count hbar) levels steps steps hbar H D R φ g l u :=
  stable (refine hp) (fun _ => by unfold steps; positivity)
    (fun _ => by unfold steps; positivity) (controlled hbar) hH hD

#print axioms refine
#print axioms controlled
#print axioms simultaneous

end ADM.Gowdy.VolumeStories
