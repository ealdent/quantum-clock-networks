import InvariantGraph
import InvariantVolumeGraph

/-! # A strictly positive vertical direction using exactly spatial inputs -/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ HJ.Oscillation MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 235000

variable (u : Interaction) (Λ : ℝ) (p : Wave) (N : R)

/-- Both terms use the free scalar as an auxiliary polynomial label only. -/
def volumeTrial (n : ℕ) :=
  perturb (Interaction.const 0) 0 n p - perturb (Interaction.const 0) (1/2) n p

theorem volumeTrial_spatial (hp : p ∈ spatialKernel) (n : ℕ) :
    volumeTrial p n ∈ spatialKernel :=
  spatialKernel.sub_mem (perturb_spatial _ _ _ _ hp) (perturb_spatial _ _ _ _ hp)

theorem volumeTrial_decay : Decays (volumeTrial p) :=
  (perturb_decay _ _ _).sub (perturb_decay _ _ _)

theorem volumeTrial_first (w : J → L) :
    Decays (fun n => Calculus.D (region.shift w) (volumeTrial p n)) := by
  simp only [volumeTrial,map_sub]
  exact (first_decay _ _ w _).sub (first_decay _ _ w _)

theorem half_split :
    mult (normal (Interaction.const 0) (1/2) N).U =
    mult (normal (Interaction.const 0) 0 N).U + mult (smearedVolume N) := by
  rw [potential_split,show (2:ℝ) * (1/2) = 1 by norm_num,one_smul,mult_add]

theorem volumeTrial_kinetic {n : ℕ} (hn : n ≠ 0) :
    gravK N (volumeTrial seed n) = atom (smearedVolume N) := by
  rw [volumeTrial,map_sub,perturb_seed_kinetic _ _ _ _ hn,
    perturb_seed_kinetic _ _ _ _ hn,← mult_seed,← mult_seed,half_split,
    LinearMap.add_apply,mult_seed (smearedVolume N)]
  abel

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] {E : Wave →ₗ[ℂ] Y} (he : Admissible E)

include he in
theorem volumeTrial_limit :
    Tendsto (fun n => E (H u Λ N (volumeTrial p n))) atTop
      (𝓝 (E (mult (smearedVolume N) p))) := by
  have h := (H_limit he (Interaction.const 0) 0 N p u Λ).sub
    (H_limit he (Interaction.const 0) (1/2) N p u Λ)
  rw [half_split,LinearMap.add_apply,map_add E,neg_sub_neg,add_sub_cancel_left] at h
  simpa only [volumeTrial,map_sub] using h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)

theorem vertical (hp : p ∈ spatialKernel) :
    (0,s.embed (mult metric.v p)) ∈ closure (s.spatialGraph u Λ) := by
  have h := volumeTrial_limit u Λ p 1 (sample_ok s)
  rw [smeared_one] at h
  exact mem_closure_of_tendsto (((volumeTrial_decay p).strong s).prodMk_nhds h)
    (Eventually.of_forall fun n => s.spatialGraph_mem u Λ (volumeTrial_spatial p hp n))

theorem nonclosable (hμ : μ ≠ 0) :
    ∃ y : Lp ℂ 2 μ, y ≠ 0 ∧ (0,y) ∈ closure (s.spatialGraph u Λ) := by
  refine ⟨_,?_,vertical u Λ seed s (mem_spatialKernel.mpr D_seed)⟩
  apply s.embed_ne hμ
  intro z
  rw [mult_seed,atom_apply]
  exact Complex.ofReal_ne_zero.mpr (volume_nonzero z)

theorem full_of_dense (h : s.VolumeDense) :
    closure (s.spatialGraph u Λ) = closure s.spatialRange ×ˢ closure s.spatialRange :=
  s.closure_spatialGraph_of_dense u Λ h (fun r => vertical u Λ r s)

theorem full_of_bounded (h : s.VolumeBound) :
    closure (s.spatialGraph u Λ) = closure s.spatialRange ×ˢ closure s.spatialRange :=
  full_of_dense u Λ s (s.bounded_volume_dense h)

#print axioms volumeTrial_spatial
#print axioms volumeTrial_decay
#print axioms volumeTrial_first
#print axioms volumeTrial_kinetic
#print axioms volumeTrial_limit
#print axioms vertical
#print axioms nonclosable
#print axioms full_of_dense
#print axioms full_of_bounded
end ADM.Quantum.Invariant
