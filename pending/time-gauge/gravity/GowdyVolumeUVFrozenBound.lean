import GowdyVolumeUVFrozenBoundBase
import GowdyVolumeUVFrozenEstMetric

/-! # Summable overlap control for a fixed instantaneous generator -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

/-- A single summable envelope applies to both overlap errors, uniformly in
two evolution times in the prescribed compact interval. -/
theorem fixed_over {k : ℝ} (_hk : k ≠ 0) (b L U : ℝ)
    (f : Product.Word ground) (hf : ∀ n, ∃ z, f.val n = ray z) :
    ∃ w : ℕ → ℝ, Summable w ∧ (∀ n, 0 ≤ w n) ∧
      ∀ t ∈ Icc L U, ∀ u ∈ Icc L U, ∀ n : ℕ,
        let z := ⟪fixedSite (shearRate (omega k n) b) u (f.val n),
          fixedSite (shearRate (omega k n) b) t (f.val n)⟫_ℂ
        ‖z-1‖ ≤ w n * |t-u| ∧ 1-z.re ≤ w n * |t-u|^2 := by
  let g (n : ℕ) := shearRate (omega k n) b
  choose label hlabel using hf
  choose D hD hlip using fun n => fixedSite_over (g n) L U (label n)
  obtain ⟨w,hs,hw,hh⟩ := vacuum_metric_modes k b
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hh.and (eventually_ge_atTop (Product.level f)))
  refine ⟨fun n => if N ≤ n then w n else D n,?_,?_,?_⟩
  · apply hs.congr_atTop
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (if_pos hn).symm
  · intro n
    dsimp only
    split
    · exact hw n
    · exact hD n
  intro t ht u hu n
  dsimp only
  by_cases hn : N ≤ n
  · obtain ⟨hd,hf'⟩ := hN n hn
    have hvac : f.val n = ray vacLabel := by
      rw [Product.after_level f n hf',ray_vacLabel]; rfl
    rw [if_pos hn,hvac,fixedSite_label,fixedSite_label,abs_sub_comm t u]
    exact hd u t (fixedLabel (g n) u vacLabel) (fixedLabel (g n) t vacLabel) rfl rfl
  · rw [if_neg hn,hlabel n]
    exact hlip n t ht u hu

/-- Thus the frozen oscillator family has a phase-sensitive infinite tensor product. -/
theorem fixed_admissible {k : ℝ} (hk : k ≠ 0) (b t : ℝ) :
    VolumeUVProduct.Admissible ground (fun n => fixedSite (shearRate (omega k n) b) t) := by
  have hf (n : ℕ) : ∃ z, (Product.reference ground).val n = ray z :=
    ⟨vacLabel,ray_vacLabel.symm⟩
  obtain ⟨w,hs,_,he⟩ := fixed_over hk b (min 0 t) (max 0 t) (Product.reference ground) hf
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hs.mul_right |t|)
  have h := (he t right_mem_uIcc 0 left_mem_uIcc n).1
  rw [fixedSite_zero,sub_zero] at h
  exact h

#print axioms fixed_over
#print axioms fixed_admissible

end ADM.Gowdy.VolumeUV.Frozen
