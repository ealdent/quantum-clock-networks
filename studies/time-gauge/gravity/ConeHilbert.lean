import ConeHilbertContinuity
import ConeHilbertEquiv

/-! # Strongly continuous observations on completed position data

First approximate a given L² amplitude by a smooth solution. The operator
estimate is locally uniform in time, so this same approximation controls both
slices in a small time interval. No uniform estimate over all times is needed.
-/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 850000
variable {κ v : ℝ} {U : ℝ × ℝ → ℝ}

theorem constant_continuous (κ : ℝ) : Continuous (constant κ) := by
  unfold constant
  fun_prop

theorem T_dist_le (hv : v ≠ 0) (hu : Regular U) (κ t : ℝ) (w y : H) :
    dist (T hv hu κ t w) (T hv hu κ t y) ≤ Real.sqrt (constant κ t) * dist w y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (T hv hu κ t).le_of_opNorm_le (T_norm_le hv hu κ t) _

theorem T_continuous (hv : v ≠ 0) (hu : Regular U) (κ : ℝ) (w : H) :
    Continuous (fun t => T hv hu κ t w) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  let M := Real.sqrt (constant κ s) + 1
  have hm : Real.sqrt (constant κ s) < M := by unfold M; linarith
  have hm' := lt_of_le_of_lt (Real.sqrt_nonneg _) hm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨f,hf⟩ := (position_dense hv hu.smooth κ).exists_dist_lt w (div_pos he hm')
  have h (t : ℝ) (ht : Real.sqrt (constant κ t) < M) :
      dist (T hv hu κ t w) (position t f) < ε/3 := by
    rw [← T_position hv hu]
    exact lt_of_le_of_lt ((T_dist_le hv hu κ t w (position 0 f)).trans
      (mul_le_mul_of_nonneg_right ht.le dist_nonneg)) ((lt_div_iff₀' hm').mp hf)
  filter_upwards [((constant_continuous κ).sqrt.continuousAt.eventually (gt_mem_nhds hm)),
    Metric.tendsto_nhds.mp ((position_continuous f).continuousAt (x := s)).tendsto (ε/3) he] with t ht hts
  apply lt_of_le_of_lt (dist_triangle4 _ (position t f) (position s f) _)
  rw [dist_comm (position s f)]
  linarith only [h t ht, h s hm, hts]

/-- Time and initial amplitude may vary together. -/
theorem T_joint (hv : v ≠ 0) (hu : Regular U) (κ : ℝ) :
    Continuous (fun p : ℝ × H => T hv hu κ p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let B := fun q : ℝ × H => Real.sqrt (constant κ q.1) * dist q.2 p.2 +
    dist (T hv hu κ q.1 p.2) (T hv hu κ p.1 p.2)
  have hb : Continuous B := (((constant_continuous κ).sqrt.comp continuous_fst).mul
    (continuous_snd.dist continuous_const)).add
      (((T_continuous hv hu κ p.2).comp continuous_fst).dist continuous_const)
  have hz : B p = 0 := by simp [B]
  have he : Tendsto B (𝓝 p) (𝓝 0) := hz ▸ hb.continuousAt.tendsto
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) he
  exact (dist_triangle _ (T hv hu κ q.1 p.2) _).trans
    (add_le_add_right (T_dist_le hv hu κ q.1 q.2 p.2) _)

#print axioms constant_continuous
#print axioms T_dist_le
#print axioms T_continuous
#print axioms T_joint
end ADM.Cone.KG.Observe
