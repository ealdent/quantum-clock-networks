import InvariantVolume
import InvariantVolumeGraphExact

/-! # Closure with the spatial constraint imposed before quantization tests

No additional bound on the volume is imposed. The full sampling
hypothesis already implies it. -/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ HJ.Oscillation MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable (u : Interaction) (Λ : ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)

theorem full_spatial :
    closure (s.spatialGraph u Λ) = closure s.spatialRange ×ˢ closure s.spatialRange :=
  full_of_bounded u Λ s s.volumeBound

theorem arbitrary_output (p q : Wave) (hp : p ∈ spatialKernel) (hq : q ∈ spatialKernel) :
    (s.embed p,s.embed q) ∈ closure (s.spatialGraph u Λ) := by
  rw [full_spatial]
  exact ⟨subset_closure ⟨p,hp,rfl⟩,subset_closure ⟨q,hq,rfl⟩⟩

theorem all_lapse_sequence (p : Wave) (hp : p ∈ spatialKernel) (hk : ∀ N, gravK N p = 0) :
    ∃ F : ℕ → Wave,
      (∀ n, F n ∈ spatialKernel ∧ ∀ N M, S N M (F n) = 0) ∧
      Tendsto (fun n => s.embed (F n)) atTop (𝓝 (s.embed p)) ∧
      (∀ N, Tendsto (fun n => s.embed (H u Λ N (F n))) atTop (𝓝 0)) ∧
      (∀ z, Tendsto (fun n => (F n).val z) atTop (𝓝 (p.val z))) ∧
      (∀ N z, Tendsto (fun n => (H u Λ N (F n)).val z) atTop (𝓝 0)) := by
  refine ⟨fun n => p + perturb u Λ n p,fun n => ?_,?_,fun N => ?_,fun z => ?_,fun N z => ?_⟩
  · have h := spatialKernel.add_mem hp (perturb_spatial u Λ n p hp)
    exact ⟨h,spatial_structure h⟩
  · simpa only [map_add,add_zero] using ((perturb_decay u Λ p).strong s).const_add (s.embed p)
  · simpa only [hk,map_zero] using add_output (sample_ok s) u Λ p N
  · simpa only [Submodule.coe_add,Pi.add_apply,add_zero] using
      ((perturb_decay u Λ p).point z).const_add (p.val z)
  · have h := add_output (point_ok z) u Λ p N
    rw [hk,map_zero] at h
    exact h

theorem apparent_seed (v : Interaction) (δ : ℝ) :
    (input s.embed seed,0) ∈ closure (joint s.embed (H v δ)) :=
  apparent (sample_ok s) v δ seed (mem_spatialKernel.mpr D_seed) gravK_seed

theorem apparent_volume :
    (input s.embed (atom metric.v),0) ∈ closure (joint s.embed (H u Λ)) := by
  apply apparent (sample_ok s) u Λ _ _ (fun N => gravK_atom N metric.v)
  rw [← mult_seed]
  exact Sampling.preserves_volume (mem_spatialKernel.mpr D_seed)

theorem seed_residual {n : ℕ} (hn : n ≠ 0) (N : R) :
    H u Λ N (seed + perturb u Λ n seed) = mult (normal u Λ N).U (perturb u Λ n seed) := by
  rw [H_base,LinearMap.add_apply,map_add,map_add,gravK_seed,zero_add,
    perturb_seed_kinetic _ _ _ _ hn,mult_seed,neg_add_cancel_left]

#print axioms full_spatial
#print axioms arbitrary_output
#print axioms all_lapse_sequence
#print axioms apparent_seed
#print axioms apparent_volume
#print axioms seed_residual
end ADM.Quantum.Invariant
