import GowdyVolumeUVDenseUnitary

/-! # Strong convergence and continuity tested on squeezed states -/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 2800

variable {ι : Type*} {l : Filter ι} {A : ι → Product.Op Oscillator}
    {B : Product.Op Oscillator}

theorem ray_tendsto
    (h : ∀ z, Tendsto (fun i => A i (ray z)) l (𝓝 (B (ray z))))
    (x : Oscillator) : Tendsto (fun i => A i x) l (𝓝 (B x)) := by
  have hs (u : Oscillator) (hu : u ∈ Submodule.span ℂ (Set.range ray)) :
      Tendsto (fun i => A i u) l (𝓝 (B u)) := by
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨z,rfl⟩ := hu; exact h z
    | zero => simp only [map_zero]; exact tendsto_const_nhds
    | add u v _ _ hu hv => simp only [map_add]; exact hu.add hv
    | smul c u _ hu => simp only [map_smul]; exact tendsto_const_nhds.smul hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨u,hu,hd⟩ := ray_dense.exists_dist_lt x hp
  filter_upwards [Metric.tendsto_nhds.mp (hs u hu) (ε/3) hp] with i hi
  change dist (A i u) (B u) < _ at hi
  apply lt_of_le_of_lt (dist_triangle4 _ (A i u) (B u) _)
  rw [(A i).isometry.dist_eq, B.isometry.dist_eq, dist_comm u]
  linarith

theorem ray_tendsto_apply
    (h : ∀ z, Tendsto (fun i => A i (ray z)) l (𝓝 (B (ray z))))
    {f : ι → Oscillator} {x : Oscillator} (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => A i (f i)) l (𝓝 (B x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hf _ hp,
    Metric.tendsto_nhds.mp (ray_tendsto h x) _ hp] with i hi hk
  apply lt_of_le_of_lt (dist_triangle _ (A i x) _)
  rw [(A i).isometry.dist_eq, ← add_halves ε]
  exact add_lt_add hi hk

theorem ray_strong [TopologicalSpace ι]
    (h : ∀ z, Continuous (fun i => A i (ray z))) (x : Oscillator) :
    Continuous (fun i => A i x) :=
  continuous_iff_continuousAt.mpr fun i => ray_tendsto
    (A := A) (B := A i) (fun z => (h z).tendsto i) x

theorem ray_joint [TopologicalSpace ι]
    (h : ∀ z, Continuous (fun i => A i (ray z))) :
    Continuous (fun p : ι × Oscillator => A p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun p =>
    ray_tendsto_apply (A := fun q : ι × Oscillator => A q.1) (B := A p.1)
      (fun z => ((h z).comp continuous_fst).tendsto p) (continuous_snd.tendsto p)

#print axioms ray_tendsto
#print axioms ray_tendsto_apply
#print axioms ray_strong
#print axioms ray_joint

end ADM.Gowdy.VolumeUV
