import ShearCovariantMeasurement
import Mathlib.Topology.Algebra.Module.WeakDual

/-! # What a real line of orthonormal preparations excludes
The weak discontinuity is witnessed by a single fixed scalar functional
at each time. A separate range argument rules out even almost-everywhere
strong measurability for diffuse parameter measures.
-/

noncomputable section
namespace ADM.Quantum.Shear
open MeasureTheory Set Filter TopologicalSpace
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 210000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {v : ℝ → H}

theorem distance_sq (ho : Orthonormal ℂ v) {s t : ℝ} (hst : s ≠ t) :
    dist (v s) (v t) ^ 2 = 2 := by
  rw [dist_eq_norm,norm_sub_sq (𝕜:=ℂ),ho.1 s,ho.1 t,ho.2 hst,map_zero]
  norm_num

theorem separable_preimage (ho : Orthonormal ℂ v) {s : Set H} (hs : IsSeparable s) :
    (v ⁻¹' s).Countable := by
  obtain ⟨d,_,hd,hcl⟩ := hs.exists_countable_dense_subset
  haveI : Countable d := Set.countable_coe_iff.mpr hd
  have e (t : v ⁻¹' s) : ∃ y : d, dist (v t) y < 1/2 := by
    obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp (hcl t.property) (1/2) (by norm_num)
    exact ⟨⟨y,hy⟩,he⟩
  choose c hc using e
  have hi : Function.Injective c := by
    intro t u h
    apply Subtype.ext
    by_contra e
    have ht := hc t
    rw [h] at ht
    have he := dist_triangle_right (v t) (v u) (c u)
    have hh : dist (v t) (v u) < 1 := by linarith [hc u]
    nlinarith [distance_sq ho e,dist_nonneg (x:=v t) (y:=v u)]
  exact Set.countable_coe_iff.mp hi.countable

theorem orbit_nonseparable (ho : Orthonormal ℂ v) : ¬ SeparableSpace H := by
  intro hc
  have h : (univ : Set ℝ).Countable := by
    simpa using separable_preimage ho (isSeparable_univ_iff.mpr hc)
  exact (NeZero.ne (volume : Measure ℝ)) (Measure.measure_univ_eq_zero.mp (h.measure_zero volume))

theorem orbit_nonmeasurable (ho : Orthonormal ℂ v)
    (μ : Measure ℝ) [NoAtoms μ] [NeZero μ] : ¬ AEStronglyMeasurable v μ := by
  intro hm
  obtain ⟨s,hs,h⟩ := hm.isSeparable_ae_range
  have e : ∀ᵐ t ∂μ, v t ∉ s := by
    rw [ae_iff]
    simp only [not_not]
    exact (separable_preimage ho hs).measure_zero μ
  obtain ⟨t,ht,he⟩ := (h.and e).exists
  exact he ht

theorem scalar_jump (ho : Orthonormal ℂ v) (s : ℝ) :
    ¬ ContinuousAt (fun t => ⟪v s,v t⟫_ℂ) s := by
  intro hc
  have h₀ : Tendsto (fun t => ⟪v s,v t⟫_ℂ) (𝓝[≠] s) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ho.2 (Ne.symm (show t ≠ s from ht))).symm
  have hk := tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds) h₀
  exact (ho.ne_zero s) (inner_self_eq_zero.mp hk)

theorem orbit_not_weak (ho : Orthonormal ℂ v) (s : ℝ) :
    ¬ ContinuousAt (fun t => toWeakSpace ℂ H (v t)) s := by
  intro hc
  have h : Continuous (fun x : WeakSpace ℂ H => ⟪v s,(toWeakSpace ℂ H).symm x⟫_ℂ) :=
    WeakBilin.eval_continuous (topDualPairing ℂ H).flip (innerSL ℂ (v s))
  exact scalar_jump ho s (h.continuousAt.comp hc)

theorem orbit_not_strong (ho : Orthonormal ℂ v) (s : ℝ) : ¬ ContinuousAt v s := by
  intro hc
  exact orbit_not_weak ho s ((toWeakSpaceCLM ℂ H).continuous.continuousAt.comp hc)

theorem phase_orthonormal (ho : Orthonormal ℂ v) (a : ℝ → ℂ) (ha : ∀ s, ‖a s‖ = 1) :
    Orthonormal ℂ (fun t => a t • v t) := by
  refine ⟨fun s => by rw [norm_smul,ha,ho.1,one_mul],fun i j hij => ?_⟩
  dsimp only
  rw [inner_smul_left,inner_smul_right,ho.2 hij,mul_zero,mul_zero]

/-- The measurement forces all these failures without any choice of
regularity for the group action. -/
structure DiscreteOrbit (v : ℝ → H) : Prop where
  orthonormal : Orthonormal ℂ v
  jump : ∀ s, ¬ ContinuousAt (fun t => ⟪v s,v t⟫_ℂ) s
  weak : ∀ s, ¬ ContinuousAt (fun t => toWeakSpace ℂ H (v t)) s
  strong : ∀ s, ¬ ContinuousAt v s
  nonseparable : ¬ SeparableSpace H
  nonmeasurable : ∀ (μ : Measure ℝ) [NoAtoms μ] [NeZero μ], ¬ AEStronglyMeasurable v μ

theorem discrete_of_orthonormal (ho : Orthonormal ℂ v) : DiscreteOrbit v :=
  ⟨ho,scalar_jump ho,orbit_not_weak ho,orbit_not_strong ho,orbit_nonseparable ho,
    orbit_nonmeasurable ho⟩

theorem DiscreteOrbit.rephase (h : DiscreteOrbit v) (a : ℝ → ℂ) (ha : ∀ s, ‖a s‖ = 1) :
    DiscreteOrbit (fun t => a t • v t) := discrete_of_orthonormal (phase_orthonormal h.orthonormal a ha)

#print axioms distance_sq
#print axioms orbit_nonseparable
#print axioms orbit_nonmeasurable
#print axioms orbit_not_weak
#print axioms discrete_of_orthonormal
#print axioms DiscreteOrbit.rephase
end ADM.Quantum.Shear
