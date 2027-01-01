import GowdyVolumeRobustBandPair

/-! # Maximal contrast in a single orientation with bounded absolute bandwidth -/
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

/-- Radiation is either the pinned field configuration or the flat superposition.
In both cases compare the two probabilities on the very same product vector. -/
def distinguishes {N : ℕ} [NeZero N] {δ : ℝ}
    (D : Cut (regulator N m δ η hbar))
    (F : Cut (VolumeMoving.physical (lattice N m δ η hbar))) (R c t ε : ℝ) : Prop :=
  Witness D F (state N m 2 2 hbar) N R c t (1-ε) ∨
  Witness F D (state N m 0 0 hbar) N R c t (1-ε)

/-- The width may depend on t and the tolerance. It is independent of all later
choices of site count, both scalar corrections and the threshold. -/
theorem positive_band (hm : 3 ≤ m) (hη : 0 < η) (hℏ : 0 < hbar) (δ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, t ≠ 0 → |t| ≤ r →
    ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ (N : ℕ) [NeZero N], R < N →
      ∀ (D : Cut (regulator N m δ η hbar))
        (F : Cut (VolumeMoving.physical (lattice N m δ η hbar))) (c : ℝ),
        distinguishes D F R c t ε := by
  obtain ⟨r,hr,hd⟩ := VolumeContrast.contrast hm hη hℏ δ
  obtain ⟨C,_,hC⟩ := VolumeContrast.action_bounds m δ η hbar
  refine ⟨min 1 r,by positivity,?_⟩
  intro t ht ht' ε hε
  by_contra! h
  choose N hN hl D F c hx using h
  have hgo : Tendsto N atTop atTop := tendsto_atTop_mono (fun i => (hl i).le) tendsto_id
  letI : ∀ i, NeZero (N i) := hN
  obtain ⟨i,hi⟩ := band_pair hgo D F (C := C)
    (show 0 < hbar^2 / (4*η^2) * t^2 by positivity)
    (fun i v hv => hC (N i) v t hv (le_min_iff.mp ht').1)
    (fun i => hd (N i) t (le_min_iff.mp ht').2) 0 hε
  exact hx i (hi.imp (fun h => h.move _) (fun h => h.move _))

#print axioms positive_band

end ADM.Gowdy.VolumeRobust
