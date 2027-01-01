import GowdyVolumeRigidBase

/-! # Saturation puts the wave in an energy kernel almost everywhere -/
noncomputable section
namespace ADM.Gowdy.VolumeRigid
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)
open VolumeLocal VolumeLocalClosed VolumeMult VolumeBlock
open scoped BoundedContinuousFunction
open VolumeSaturation VolumeVelocity
variable {a b t : ℝ} {x : Kin E}

theorem upper_kernel (hp : ∀ s ∈ Icc a b, VolumeMult.top G (frame G s x) = frame G s x)
    (ht : t ∈ Ioo a b) :
    ∀ᵐ u : ℝ, G.B u (upper G x t u) = 0 := by
  let f := fun r => ∫ s in t..r, upper G x s
  have hf := upper_cont G x
  have hd : HasDerivAt f (upper G x t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable t t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hs := hasDerivAt_iff_tendsto_slope.mp hd
  have hc : IsClosed {z : Kin E | ∀ᵐ u : ℝ, G.B u (z u) = 0} := by
    have h := (ae_closed G.B (0 : E →L[ℂ] F)).preimage
      ((continuous_id (X := Kin E)).prodMk continuous_id)
    simpa only [preimage_setOf_eq,id_eq,ContinuousLinearMap.zero_apply] using h
  refine hc.mem_of_tendsto hs ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)] with s hs'
  have he : ∀ᵐ u : ℝ, G.B u (f s u) = 0 :=
    sum_lower G (hp t (Ioo_subset_Icc_self ht)) (hp s (Ioo_subset_Icc_self hs'))
  have hzero : f t = 0 := by simp [f]
  rw [slope_def_module,hzero,sub_zero,← Complex.coe_smul]
  change ∀ᵐ u : ℝ, G.B u _ = 0
  filter_upwards [he,Lp.coeFn_smul (((s-t)⁻¹:ℝ):ℂ) (f s)] with u hu hz
  rw [hz,Pi.smul_apply,map_smul,hu,smul_zero]

theorem upper_annihilated (hp : ∀ s ∈ Icc a b, VolumeMult.top G (frame G s x) = frame G s x)
    (ht : t ∈ Ioo a b) :
    ∀ᵐ u : ℝ, A.C u (upper G x t u) = 0 := by
  filter_upwards [upper_kernel G hp ht] with u hu
  rw [← G.square,ContinuousLinearMap.comp_apply,hu,map_zero]

#print axioms upper_kernel
#print axioms upper_annihilated

end ADM.Gowdy.VolumeRigid
