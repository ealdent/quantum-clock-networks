import GowdyVolumeUVCuspBase

/-! # Radiation loss on both reciprocal meshes -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate

variable {k a b A σ : ℝ}

theorem survival_mesh (hk : k ≠ 0) (hs : |σ| = 1) :
    Tendsto (fun m : ℕ => (m:ℝ) * (1 - survival k 0 (σ/m))) atTop (𝓝 (|k| / 32)) := by
  refine VolumeUVSurvive.loss (y := fun m => yieldAt (freqScale k) (σ/m)) ?_
    (Eventually.of_forall fun _ => survival_product hk _) (yield_rate hk hs)
  filter_upwards [eventually_gt_atTop 0] with m hm
  refine ⟨yield_nonneg _ _,yield_summable (freq_ne hk) ?_⟩
  rw [abs_div,hs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr
    (by rw [one_mul]; exact Nat.one_le_cast.mpr hm)

def lossCoeff (k A : ℝ) := |k| * Real.exp (-A) / 32

theorem lossCoeff_pos (hk : k ≠ 0) (A : ℝ) : 0 < lossCoeff k A := by
  unfold lossCoeff
  positivity

theorem survival_translate (hk : k ≠ 0) (A h : ℝ) :
    survival k A (A+h) = survival (k / Real.exp A) 0 h := by
  have he := tower_vac_shift hk A 0 h
  rw [add_zero] at he
  rw [survival,survival,he]

theorem survival_mesh_at (hk : k ≠ 0) (hs : |σ| = 1) (A : ℝ) :
    Tendsto (fun m : ℕ => (m:ℝ) * (1 - survival k A (A+σ/m))) atTop
      (𝓝 (lossCoeff k A)) := by
  simp only [survival_translate hk]
  have hh := survival_mesh (div_ne_zero hk (Real.exp_pos A).ne') hs
  rw [abs_div,abs_of_pos (Real.exp_pos A),div_eq_mul_inv |k|,← Real.exp_neg] at hh
  exact hh

#print axioms survival_mesh
#print axioms lossCoeff
#print axioms lossCoeff_pos
#print axioms survival_translate
#print axioms survival_mesh_at

end ADM.Gowdy.VolumeUV
