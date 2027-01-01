import GowdyVolumeKickLimitPhysical
import GowdyVolumeSize
import GowdyVolumeKick

/-! # Distinct initial derivatives at infinite spatial size

At fixed field grids the two limits have exactly the same value at
launch. The derivative gap survives the spatial limit because the
second derivative bounds depend only on the field-grid parameters. -/
noncomputable section
namespace ADM.Gowdy.VolumeKickLimit
open Filter Set VolumeProp VolumeAccel
open VolumePhase (μ)
open VolumeSites (Control CellControl Distant)
open VolumeInfluence (comm)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400

open VolumeAdditive (limit)
open VolumeSize (original shifted)
open VolumeTrial (state state_norm)
open VolumeRotor (regulator lattice)

section Limits
variable (m : ℕ) [NeZero m] (δ η hbar : ℝ)
local notation "v" n => state n m δ η hbar

private theorem point (t : ℝ) :
    Tendsto (fun n : ℕ => μ (regulator (n+1) m δ η hbar) (v (n+1)) (n+1 : ℕ) t)
      atTop (𝓝 (limit (original m δ η hbar) t)) ∧
    Tendsto (fun n : ℕ => μ (VolumeMoving.physical (lattice (n+1) m δ η hbar))
      (v (n+1)) (n+1 : ℕ) t) atTop (𝓝 (limit (shifted m δ η hbar) t)) := by
  have he := VolumeSize.energy_limits m δ η hbar (tendsto_add_atTop_nat 1)
  exact ⟨(tendstoLocallyUniformlyOn_univ.mpr he.1).tendsto_at (mem_univ t),
    (tendstoLocallyUniformlyOn_univ.mpr he.2).tendsto_at (mem_univ t)⟩

theorem initial_eq :
    limit (original m δ η hbar) 0 = limit (shifted m δ η hbar) 0 := by
  obtain ⟨ho,hm⟩ := point m δ η hbar 0
  exact tendsto_nhds_unique (ho.congr fun n =>
    VolumeKick.initial_eq (lattice (n+1) m δ η hbar) (v (n+1)) (n+1 : ℕ)) hm

end Limits

variable {m : ℕ} [NeZero m] {δ η : ℝ} (hbar : ℝ)

theorem original_rate (hm : 3 ≤ m) (hδ : 2 ≤ δ) (hη : 2 ≤ η) :
    HasDerivAt (limit (original m δ η hbar)) (hbar^2 / η^2) 0 :=
  limit_rate (fun n => VolumeKick.original_rate (N := n+1) hbar hm hδ hη)
    (fun n => original_second δ η hbar (state (n+1) m δ η hbar)
      (state_norm (n+1) m δ η hbar))
    (fun t => (point m δ η hbar t).1)

theorem moving_rate (hδ : 2 ≤ δ) (hη : 2 ≤ η) :
    HasDerivAt (limit (shifted m δ η hbar)) 0 0 :=
  limit_rate (fun n => VolumeKick.moving_rate (N := n+1) (m := m) hbar hδ hη)
    (fun n => moving_second δ η hbar (state (n+1) m δ η hbar)
      (state_norm (n+1) m δ η hbar))
    (fun t => (point m δ η hbar t).2)

theorem strict (hm : 3 ≤ m) (hδ : 2 ≤ δ) (hη : 2 ≤ η) (hℏ : 0 < hbar) :
    deriv (limit (shifted m δ η hbar)) 0 < deriv (limit (original m δ η hbar)) 0 := by
  rw [(moving_rate (m := m) hbar hδ hη).deriv,(original_rate hbar hm hδ hη).deriv]
  have he : 0 < η := by linarith
  positivity

#print axioms initial_eq
#print axioms original_rate
#print axioms moving_rate
#print axioms strict

end ADM.Gowdy.VolumeKickLimit
