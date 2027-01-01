import GowdyVolumeUVConcentration
import GowdyVolumeUVReverseBand
import GowdyArealWindowBase

/-! # Sharp detector concentration on physical Fourier packets

A normalized amplitude with position support in a short positive
interval realizes a random translation smaller than its width.
This supplies a lower comparison uniform in the target law and interval.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVGamma
open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option maxHeartbeats 600000

open ArealWindow (law law_probability law_apply event event_ae)

/-- One unit vector works simultaneously for all finite noise laws
and all target intervals. -/
theorem physical_packet {ε : ℝ} (he : 0 < ε) :
    ∃ p : Weyl.H, ‖p‖ = 1 ∧ ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (l u : ℝ),
      ν.real (Ioc l u) ≤ (law (Weyl.fourier p) ∗ ν).real (Ioc l (u+ε)) := by
  obtain ⟨g,hg,hs⟩ := VolumeUV.packet_exists he
  have h₀ : event (measurableSet_Icc (a := 0) (b := ε)) g = g := by
    apply Lp.ext
    filter_upwards [event_ae measurableSet_Icc g,hs] with q hq hm
    rw [hq]
    by_cases h : q ∈ Icc 0 ε
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h,hm h]
  have hlaw : law g (Icc 0 ε) = 1 := by
    rw [law_apply measurableSet_Icc,h₀,hg,one_pow,ENNReal.ofReal_one]
  refine ⟨Weyl.fourier.symm g, (Weyl.fourier.symm.norm_map _).trans hg,?_⟩
  intro ν _ l u
  rw [Weyl.fourier.apply_symm_apply]
  haveI : IsProbabilityMeasure (law g) := law_probability hg
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [Measure.conv,Measure.map_apply (by fun_prop) measurableSet_Ioc]
  have inclusion : Icc 0 ε ×ˢ Ioc l u ⊆
      (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Ioc l (u+ε) := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    change l < x+y ∧ x+y ≤ u+ε
    exact ⟨by linarith only [hx,hy],by linarith only [hx',hy']⟩
  simpa only [Measure.prod_prod,hlaw,one_mul] using
    (measure_mono (μ := (law g).prod ν) inclusion)

/-- A uniform interval bound for physical inputs transfers to the
unsmeared distribution, including when it has atoms. -/
theorem physical_transfer (ν : Measure ℝ) [IsFiniteMeasure ν] {B : ℝ}
    (h : ∀ p : Weyl.H, ‖p‖ = 1 → ∀ l u : ℝ, l ≤ u →
      (law (Weyl.fourier p) ∗ ν).real (Ioc l u) ≤ B * (u-l))
    (l u : ℝ) (hlu : l ≤ u) : ν.real (Ioc l u) ≤ B * (u-l) := by
  have ht : Tendsto (fun ε : ℝ => B * (u+ε-l)) (𝓝[>] 0) (𝓝 (B * (u-l))) := by
    have hc : Continuous (fun ε : ℝ => B * (u+ε-l)) := by fun_prop
    simpa only [add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  obtain ⟨p,hp,hm⟩ := physical_packet he
  exact (hm ν l u).trans (h p hp l (u+ε) (hlu.trans (le_add_of_nonneg_right he.le)))

theorem physical_optimal {α : ℝ} (ha : 0 < α) {B : ℝ}
    (h : ∀ p : Weyl.H, ‖p‖ = 1 → ∀ l u : ℝ, l ≤ u →
      (law (Weyl.fourier p) ∗ noise α).real (Ioc l u) ≤ B * (u-l)) :
    1/(Real.exp 1*α) ≤ B :=
  noise_Ioc_optimal ha (physical_transfer (noise α) h)

#print axioms physical_packet
#print axioms physical_transfer
#print axioms physical_optimal

end ADM.Gowdy.VolumeUVGamma
