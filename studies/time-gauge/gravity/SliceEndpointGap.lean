import SliceEndpointSmall

/-! # Positive mass below the extremal endpoint gives a uniform Taylor gap -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (m : Mean Ω) (p : Band Ω)


theorem Mean.partial (hp : p.Positive) {R : ℝ} (hr : 0 < R)
    (hR : ∀ ξ ∈ m.support, R * p.a ξ ≤ 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, m.avg (p.loss n) * R^n ≤ m.avg p.r - m.avg (p.root R) := by
  have h := m.mono_support (f:=∑ n ∈ Finset.range N, R^n • p.loss n)
    (g:=p.r-p.root R) (by
      intro ξ hξ
      have hd := mul_le_mul_of_nonneg_left
        (root_edge (hp ξ) (p.gap ξ) hr (hR ξ hξ) N) (p.pos ξ).le
      rw [mul_sub,mul_one,Finset.mul_sum] at hd
      rw [ContinuousMap.sum_apply,ContinuousMap.sub_apply]
      refine le_trans (le_of_eq ?_) hd
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ContinuousMap.smul_apply,smul_eq_mul,p.loss_apply]
      ring)
  simpa only [map_sum,map_smul,map_sub,smul_eq_mul,mul_comm] using h

theorem Mean.gap_pos {R : ℝ} {ξ : Ω} (hξ : ξ ∈ m.support) (hr : 0 < R)
    (h : R * p.a ξ < 1) : 0 < m.avg (p.root R) := by
  apply m.strict (fun η => mul_nonneg (p.pos η).le (Real.sqrt_nonneg _)) hξ
  exact mul_pos (p.pos ξ) (Real.sqrt_pos.mpr (mul_pos (by linarith)
    (by nlinarith [p.gap ξ])))
#print axioms Mean.partial
#print axioms Mean.gap_pos

end Endpoint

end ADM.Slice
