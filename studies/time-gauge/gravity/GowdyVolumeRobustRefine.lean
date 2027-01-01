import GowdyVolumeRobustGrid
import GowdyVolumeGapCovBase

/-! # Operator separation arbitrarily close to launch during simultaneous refinement -/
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

/-- One common site threshold for all volume readings and all admissible cuts. -/
theorem small_positive {m : ℕ} [NeZero m] {η hbar ε : ℝ}
    (hm : 3 ≤ m) (hη : 0 < η) (hℏ : 0 < hbar) (δ : ℝ) (hε : 0 < ε) :
    ∃ (t : ℝ) (n : ℕ), 0 < t ∧ t ≤ ε ∧
      ∀ (N : ℕ) [NeZero N], n ≤ N → ∀ (D : Cut (regulator N m δ η hbar))
        (F : Cut (VolumeMoving.physical (lattice N m δ η hbar))) (c : ℝ),
        1 - ε < gap D F c t := by
  obtain ⟨r,hr,hd⟩ := many_sites hm hη hℏ δ
  have hp : 0 < min ε r := lt_min hε hr
  obtain ⟨n,hn⟩ := hd (min ε r) hp.ne' (by rw [abs_of_pos hp]; exact min_le_right _ _) 0 ε hε
  refine ⟨min ε r,n,hp,min_le_left _ _,?_⟩
  intro N _ hN D F c
  exact (hn N hN D F).trans_eq (VolumeGapCov.gap_eq D.model F.model 0 c _)

/-- The time and site threshold can be chosen before fixing either energy cut.
The field grids are completely independent of these choices. -/
theorem refining {m : ℕ → ℕ} [∀ i, NeZero (m i)] {η hbar : ℕ → ℝ}
    (hm : ∀ i, 3 ≤ m i) (hη : ∀ i, 0 < η i) (hℏ : ∀ i, 0 < hbar i) (δ : ℕ → ℝ) :
    ∃ (t : ℕ → ℝ) (n : ℕ → ℕ), (∀ i, 0 < t i) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto n atTop atTop ∧
      ∀ (N : ℕ → ℕ) [∀ i, NeZero (N i)], (∀ᶠ i in atTop, n i ≤ N i) →
        ∀ (D : ∀ i, Cut (regulator (N i) (m i) (δ i) (η i) (hbar i)))
          (F : ∀ i, Cut (VolumeMoving.physical (lattice (N i) (m i) (δ i) (η i) (hbar i))))
          (c : ℕ → ℝ), Tendsto (fun i => gap (D i) (F i) (c i) (t i)) atTop (𝓝 1) := by
  choose t n hp hu h using fun i => small_positive (hm i) (hη i) (hℏ i) (δ i)
    (show 0 < 1 / ((i:ℝ) + 1) by positivity)
  have he := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨t,fun i => max i (n i),hp,tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds he (fun i => (hp i).le) hu,
    tendsto_atTop_mono (fun i => le_max_left i (n i)) tendsto_id,?_⟩
  intro N _ hN D F c
  have hd := he.const_sub 1
  rw [sub_zero] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hd tendsto_const_nhds ?_
    (Eventually.of_forall fun i => gap_le _ _ _ _)
  filter_upwards [hN] with i hi
  exact (h i (N i) ((le_max_right _ _).trans hi) (D i) (F i) (c i)).le

#print axioms small_positive
#print axioms refining

end ADM.Gowdy.VolumeRobust
