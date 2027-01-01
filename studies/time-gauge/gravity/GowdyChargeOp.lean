import GowdyChargeOpBase

/-! # Joint continuity of charged transport and shear

Unitary bounds let us test convergence on the charged columns even
when the input vector also varies.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

theorem state_tendsto_apply (d : ℕ) {ι : Type*} {l : Filter ι}
    {A : ι → Product.Op Oscillator} {B : Product.Op Oscillator}
    (h : ∀ z, Tendsto (fun i => A i (state d z)) l (𝓝 (B (state d z))))
    {f : ι → Oscillator} {x : Oscillator} (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => A i (f i)) l (𝓝 (B x)) := by
  have hs (u : Oscillator) (hu : u ∈ Submodule.span ℂ (Set.range (state d))) :
      Tendsto (fun i => A i u) l (𝓝 (B u)) := by
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨z,rfl⟩ := hu; exact h z
    | zero => simp only [map_zero]; exact tendsto_const_nhds
    | add u v _ _ hu hv => simp only [map_add]; exact hu.add hv
    | smul c u _ hu => simp only [map_smul]; exact tendsto_const_nhds.smul hu
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/4 := by positivity
  obtain ⟨u,hu,hd⟩ := (state_dense d).exists_dist_lt x hp
  filter_upwards [Metric.tendsto_nhds.mp hf _ hp,
    Metric.tendsto_nhds.mp (hs u hu) _ hp] with i hi hk
  change dist (A i u) (B u) < _ at hk
  apply lt_of_le_of_lt (dist_triangle4 _ (A i u) (B u) _)
  rw [(A i).isometry.dist_eq,B.isometry.dist_eq,dist_comm u]
  linarith only [hi,hk,hd,dist_triangle (f i) x u]

theorem state_joint (d : ℕ) {ι : Type*} [TopologicalSpace ι] {A : ι → Product.Op Oscillator}
    (h : ∀ z, Continuous (fun i => A i (state d z))) :
    Continuous (fun p : ι × Oscillator => A p.1 p.2) :=
  continuous_iff_continuousAt.mpr fun p =>
    state_tendsto_apply d (A := fun q : ι × Oscillator => A q.1) (B := A p.1)
      (fun z => ((h z).comp continuous_fst).tendsto p) (continuous_snd.tendsto p)

theorem evolve_joint (d : ℕ) :
    Continuous (fun p : (ℝ × ℝ × ℝ) × Oscillator =>
      evolve d p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  apply state_joint d (A := fun p : ℝ × ℝ × ℝ => evolve d p.1 p.2.1 p.2.2)
  intro z
  simp only [evolve_state]
  have hc : Continuous (fun p : ℝ × ℝ × ℝ => offset d p.1 p.2.1 p.2.2) := by
    unfold offset
    fun_prop
  have hz : Continuous (fun p : ℝ × ℝ × ℝ => labelStep p.1 p.2.1 p.2.2 z) :=
    labelStep_joint.comp (continuous_id.prodMk continuous_const)
  exact (Weyl.phase_cont.comp hc).smul ((state_continuous d).comp hz)

theorem evolve_continuous (d : ℕ) (x : Oscillator) :
    Continuous (fun p : ℝ × ℝ × ℝ => evolve d p.1 p.2.1 p.2.2 x) := by
  have hc : Continuous (fun p : ℝ × ℝ × ℝ => (p,x)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using (evolve_joint d).comp hc

theorem shift_joint (d : ℕ) :
    Continuous (fun p : ℝ × Oscillator => shift d p.1 p.2) := by
  apply state_joint d (A := shift d)
  intro z
  simp only [shift_state]
  have hc : Continuous (fun g : ℝ => (g,z)) := continuous_id.prodMk continuous_const
  have hz := kickLabel_joint.comp hc
  simpa only [Function.comp_def] using (state_continuous d).comp hz

theorem shift_continuous (d : ℕ) (x : Oscillator) :
    Continuous (fun g : ℝ => shift d g x) := by
  have hc : Continuous (fun g : ℝ => (g,x)) := continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using (shift_joint d).comp hc

#print axioms state_tendsto_apply
#print axioms state_joint
#print axioms evolve_joint
#print axioms evolve_continuous
#print axioms shift_joint
#print axioms shift_continuous

end ADM.Gowdy.VolumeUV.Charged
