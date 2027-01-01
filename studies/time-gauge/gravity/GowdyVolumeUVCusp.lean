import GowdyVolumeUVCuspOverlap
import GowdyVolumeUVInterpolate

/-! # Exact two-sided vacuum loss for arbitrary steps -/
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

theorem survival_bound (A K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b k : ℝ}, |a| ≤ 1 → |b| ≤ 1 → k ≠ 0 → |k| ≤ K →
      1 - survival k (A+a) (A+b) ≤ C * |a-b| := by
  obtain ⟨D,hD,hd⟩ := short_from A K
  refine ⟨4*D+1,by positivity,?_⟩
  intro a b k ha hb hk hK
  rw [abs_sub_comm a b]
  rcases eq_or_ne b a with rfl|hne
  · rw [survival,tower_self,inner_self_eq_norm_sq_to_K,vacuum_unit]
    simp
  by_cases hh : |b-a| ≤ 1
  · obtain ⟨hm,hl,hu⟩ := cutIndex_bounds (abs_pos.mpr (sub_ne_zero.mpr hne)) hh
    have hw := hd hm ha hb hl hk hK
    have hn := norm_sub_norm_le (phase (-(k*(delta (A+a) (A+b) * «partial» (cutIndex (b-a))))))
      ⟪Ω,tower k (A+a) (A+b) Ω⟫_ℂ
    rw [phase_norm,norm_sub_rev] at hn
    have hu' := mul_le_mul_of_nonneg_left hu hD.le
    rw [← mul_div_assoc,mul_one] at hu'
    unfold survival
    nlinarith only [hn,hw,hu',abs_nonneg (b-a),
      sq_nonneg (‖⟪Ω,tower k (A+a) (A+b) Ω⟫_ℂ‖-1)]
  · nlinarith only [not_le.mp hh,(survival_mem k (A+a) (A+b)).1,
      mul_nonneg hD.le (abs_nonneg (b-a))]

theorem survival_cusp (hk : k ≠ 0) (A : ℝ) :
    Tendsto (fun h : ℝ => (1 - survival k A (A+h)) / |h|)
      (𝓝[≠] 0) (𝓝 (lossCoeff k A)) := by
  simp only [← rayLoss_sq]
  refine VolumeUVInterpolate.extend ?_ ?_
  · intro σ hs
    simp only [rayLoss_sq]
    exact survival_mesh_at hk hs A
  · obtain ⟨C,hC,hb⟩ := survival_bound A |k|
    exact ⟨C,hC,fun ha hc => (rayLoss_compare ..).trans (hb ha hc hk le_rfl)⟩

#print axioms survival_bound
#print axioms survival_cusp

end ADM.Gowdy.VolumeUV
