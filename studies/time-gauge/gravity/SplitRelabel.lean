import SplitRelabelCopies

/-! # The strong operator topology on the relabeling representation -/
noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace Filter Finset UniformSpace
open Moment (variance)
open scoped InnerProductSpace ComplexConjugate Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


variable {ι : Type*} {l : Filter ι} (A : R ≃+ R) (hA : ∀ f, variance (A f) = variance f)
  (B : ι → R ≃+ R) (hB : ∀ i f, variance (B i f) = variance f)

private theorem relabel_pack (h : ∀ f, Tendsto (fun i => variance (B i f - A f)) l (𝓝 0))
    (a : Family) :
    Tendsto (fun i => relabel (B i) (hB i) (pack a)) l (𝓝 (relabel A hA (pack a))) := by
  simp only [pack_sum,map_sum,relabel_η]
  apply tendsto_finset_sum
  intro f _
  simpa only [T_η,add_zero] using strong_of_variance (h f) (η 0 (a f))

theorem relabel_strong_iff :
    (∀ z : K, Tendsto (fun i => relabel (B i) (hB i) z) l (𝓝 (relabel A hA z))) ↔
      (∀ f, Tendsto (fun i => variance (B i f - A f)) l (𝓝 0)) := by
  constructor
  · intro h f
    apply variance_of_strong (f:=0) vacuum_input_ne_zero
    simpa only [T_η,add_zero,relabel_η] using h (η f (embed 1))
  intro h z
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp pack_dense z _ he
  filter_upwards [Metric.tendsto_nhds.mp (relabel_pack A hA B hB h a) _ he] with i hi
  refine (dist_triangle4 _ (relabel (B i) (hB i) (pack a)) (relabel A hA (pack a)) _).trans_lt ?_
  rw [(relabel (B i) (hB i)).isometry.dist_eq,(relabel A hA).isometry.dist_eq,
    dist_comm (pack a) z]
  linarith

theorem relabel_identity_iff :
    (∀ z : K, Tendsto (fun i => relabel (B i) (hB i) z) l (𝓝 z)) ↔
      (∀ f, Tendsto (fun i => variance (B i f - f)) l (𝓝 0)) := by
  have h := relabel_strong_iff (l:=l) (AddEquiv.refl R) (fun _ => rfl) B hB
  rw [relabel_refl] at h
  exact h

theorem relabel_moving
    (h : ∀ f, Tendsto (fun i => variance (B i f - A f)) l (𝓝 0))
    {w : ι → K} {z : K} (hw : Tendsto w l (𝓝 z)) :
    Tendsto (fun i => relabel (B i) (hB i) (w i)) l (𝓝 (relabel A hA z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₁ := (relabel_strong_iff A hA B hB).mpr h z
  have he : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hw _ he,Metric.tendsto_nhds.mp h₁ _ he] with i hi hj
  refine (dist_triangle _ (relabel (B i) (hB i) z) _).trans_lt ?_
  rw [(relabel (B i) (hB i)).isometry.dist_eq]
  linarith

/-- Joint continuity in the control and the state, for any topological control space. -/
theorem relabel_joint_iff [TopologicalSpace ι] :
    Continuous (fun p : ι × K => relabel (B p.1) (hB p.1) p.2) ↔
      ∀ i f, Tendsto (fun j => variance (B j f - B i f)) (𝓝 i) (𝓝 0) := by
  constructor
  · intro hc i
    apply (relabel_strong_iff (B i) (hB i) B hB).mp
    intro z
    exact (hc.comp (continuous_id.prodMk (continuous_const (y:=z)))).tendsto i
  intro h
  rw [continuous_iff_continuousAt]
  intro p
  exact relabel_moving (B p.1) (hB p.1) (fun q : ι × K => B q.1) (fun q => hB q.1)
    (fun f => (h p.1 f).comp (continuous_fst.tendsto p)) (continuous_snd.tendsto p)

#print axioms relabel_strong_iff
#print axioms relabel_identity_iff
#print axioms relabel_moving
#print axioms relabel_joint_iff
end ADM.Split.Finite.GNS
