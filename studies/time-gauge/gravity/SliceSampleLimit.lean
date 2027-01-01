import SliceSampleLimitAction
import SliceMesh
import SliceDirectEinstein

/-! # Sampling the compact atlas parameter on a finite mesh -/
noncomputable section
namespace ADM.Slice.Sample
open Filter
open scoped Topology
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion.Moving (Segment)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1200000

variable {s c a T ε : ℝ} {u : Atlas s c} {γ : ℝ → Quantum.TorusAtlas.State}
  (b : Gauge u) (q : Segment u a T ε γ) (hT : 0 < T)

/-- The history parameter map fixes each grid representative, even when the
input history lies outside the compact band. -/
theorem atlas_grid_error {δ : ℝ} (g : Mesh.Grid (2*T) δ) (η : ℝ) :
    |(Direct.atlasBundle b q hT).p (g.value (g.sample η)) -
      (Direct.atlasBundle b q hT).p η| ≤ δ := by
  change |Fiber.clipped (2*T) (g.value (g.sample η)) - Family.index T η| ≤ δ
  rw [Fiber.clipped_eq (g.bound _)]
  exact g.sample_error hT η

/-- This supplies the parameter hypothesis of all four section limits
with tags `(g n).sample` and representatives `(g n).value`. -/
theorem atlas_grid_limit {δ : ℕ → ℝ} (g : ∀ n, Mesh.Grid (2*T) (δ n))
    (hδ : Tendsto δ atTop (𝓝 0)) (η : ℝ) :
    Tendsto (fun n => (Direct.atlasBundle b q hT).p ((g n).value ((g n).sample η))) atTop
      (𝓝 ((Direct.atlasBundle b q hT).p η)) := by
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  filter_upwards [hδ.eventually (gt_mem_nhds hr)] with n hn
  rw [Real.dist_eq]
  exact (atlas_grid_error b q hT (g n) η).trans_lt hn

/-- The explicit uniform grid needs only a positive width tending to zero.
The bound is independent of the packet and the underlying real label η. -/
theorem uniform_grid_limit {δ : ℕ → ℝ} (hd : ∀ n, 0 < δ n)
    (hδ : Tendsto δ atTop (𝓝 0)) (η : ℝ) :
    Tendsto (fun n =>
      let g := Mesh.uniform (show 0 < 2*T by positivity) (hd n)
      (Direct.atlasBundle b q hT).p (g.value (g.sample η))) atTop
      (𝓝 ((Direct.atlasBundle b q hT).p η)) :=
  atlas_grid_limit b q hT (fun n => Mesh.uniform (by positivity) (hd n)) hδ η

#print axioms atlas_grid_error
#print axioms atlas_grid_limit
#print axioms uniform_grid_limit
end ADM.Slice.Sample
