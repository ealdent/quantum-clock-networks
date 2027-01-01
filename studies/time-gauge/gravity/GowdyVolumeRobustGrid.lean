import GowdyVolumeRobustPair
import GowdyVolumeContrast

/-! # Independent subtractions cannot reconcile the two clocks at fixed field grid -/
noncomputable section
namespace ADM.Gowdy.VolumeRobust
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory History VolumeProp VolumePhase VolumeStrong VolumeChannel
open VolumeRotor VolumeTrial
open VolumeCrossing (crossing)
open VolumeSubtract (Cut)
open scoped InnerProductSpace ENNReal
variable {m : ℕ} [NeZero m] {η hbar : ℝ}

/-- At fixed field grid, the site limit has maximal distance for any cut. -/
theorem fixed_grid (hm : 3 ≤ m) (hη : 0 < η) (hℏ : 0 < hbar) (δ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ≠ 0 → |t| ≤ r →
    ∀ (N : ℕ → ℕ) [∀ i, NeZero (N i)], Tendsto N atTop atTop →
    ∀ (D : ∀ i, Cut (regulator (N i) m δ η hbar))
      (F : ∀ i, Cut (VolumeMoving.physical (lattice (N i) m δ η hbar))) (c : ℝ),
      Tendsto (fun i => gap (D i) (F i) c t) atTop (𝓝 1) := by
  obtain ⟨r,hr,hd⟩ := VolumeContrast.contrast hm hη hℏ δ
  obtain ⟨C,_,hC⟩ := VolumeContrast.action_bounds m δ η hbar
  refine ⟨min 1 r,by positivity,?_⟩
  intro t ht ht' N _ hN D F c
  exact separated_pair hN D F (C := C)
    (show 0 < hbar^2 / (4*η^2) * t^2 by positivity)
    (fun i v hv => hC (N i) v t hv (le_min_iff.mp ht').1)
    (fun i => hd (N i) t (le_min_iff.mp ht').2) c

/-- The site threshold is independent of the subtraction prescriptions. -/
theorem many_sites (hm : 3 ≤ m) (hη : 0 < η) (hℏ : 0 < hbar) (δ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ≠ 0 → |t| ≤ r →
    ∀ c ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ (N : ℕ) [NeZero N], n ≤ N →
      ∀ (D : Cut (regulator N m δ η hbar))
        (F : Cut (VolumeMoving.physical (lattice N m δ η hbar))),
        1 - ε < gap D F c t := by
  obtain ⟨r,hr,hd⟩ := fixed_grid hm hη hℏ δ
  refine ⟨r,hr,?_⟩
  intro t ht ht' c ε hε
  by_contra! h
  choose N hN hl D F hx using h
  have hgo : Tendsto N atTop atTop :=
    tendsto_atTop_mono hl tendsto_id
  letI : ∀ i, NeZero (N i) := hN
  have hlim := hd t ht ht' N hgo D F c
  exact (show 1-ε < 1 by linarith).not_ge
    (le_of_tendsto hlim (Eventually.of_forall hx))

#print axioms fixed_grid
#print axioms many_sites

end ADM.Gowdy.VolumeRobust
