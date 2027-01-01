import GowdyVolumeRobustPositive

/-! # Orientation and bandwidth through field refinement -/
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

/-- On arbitrary field grids, use a vanishing relative bandwidth and a vanishing
measurement error. Both the time and allowed width are fixed before any cut. -/
theorem refining_band {m : ℕ → ℕ} [∀ i, NeZero (m i)] {η hbar : ℕ → ℝ}
    (hm : ∀ i, 3 ≤ m i) (hη : ∀ i, 0 < η i) (hℏ : ∀ i, 0 < hbar i) (δ : ℕ → ℝ) :
    ∃ (t : ℕ → ℝ) (R : ℕ → ℕ), (∀ i, 0 < t i) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ (i N : ℕ) [NeZero N], (i+1)*R i < N →
        ∀ (D : Cut (regulator N (m i) (δ i) (η i) (hbar i)))
          (F : Cut (VolumeMoving.physical (lattice N (m i) (δ i) (η i) (hbar i))))
          (c : ℝ), (R i:ℝ) / N < 1 / ((i:ℝ)+1) ∧
            distinguishes D F (R i) c (t i) (1 / ((i:ℝ)+1)) := by
  choose r hr h using fun i => positive_band (hm i) (hη i) (hℏ i) (δ i)
  let t : ℕ → ℝ := fun i => min (1 / ((i:ℝ)+1)) (r i)
  have ht (i : ℕ) : 0 < t i := lt_min (by positivity) (hr i)
  choose R hR using fun i => h i (t i) (ht i).ne' (by rw [abs_of_pos (ht i)]; exact min_le_right _ _)
    (1 / ((i:ℝ)+1)) (by positivity)
  refine ⟨t,R,ht,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (ht i).le) (fun i => min_le_left _ _),?_⟩
  intro i N _ hN D F c
  refine ⟨?_,hR i N (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hN) D F c⟩
  have hpos : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [div_lt_div_iff₀ hpos (by positivity),one_mul,mul_comm]
  exact_mod_cast hN

#print axioms refining_band

end ADM.Gowdy.VolumeRobust
