import InvariantRead

/-! # On the exact spatial kernel the all-lapse graph closure loses the potential

The first coordinate records the input and all its first variations.
The second coordinate records the action of every prescribed lapse.
Only convergence for each fixed probe is used. -/
noncomputable section
namespace ADM.Quantum.Invariant
open TorusSpace Wheeler HJ HJ.Oscillation MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 260000

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] {E : Wave →ₗ[ℂ] Y} (he : Admissible E)
  (u : Interaction) (Λ : ℝ) (p : Wave) (hp : p ∈ spatialKernel)

def input (e : Wave →ₗ[ℂ] Y) (q : Wave) : Y × ((J → L) → Y) :=
  (e q, fun w => e (Calculus.D (region.shift w) q))

def joint (e : Wave →ₗ[ℂ] Y) (A : R → Module.End ℂ Wave) :
    Set ((Y × ((J → L) → Y)) × (R → Y)) :=
  (fun q => (input e q, fun N => e (A N q))) '' (spatialKernel : Set Wave)

include he

omit [IsTopologicalAddGroup Y] in
theorem correction_input :
    Tendsto (fun n => input E (perturb u Λ n p)) atTop (𝓝 0) :=
  (input_limit he u Λ p).prodMk_nhds (tendsto_pi_nhds.mpr (first_limit he u Λ p))

private theorem input_add :
    Tendsto (fun n => input E (p + perturb u Λ n p)) atTop (𝓝 (input E p)) := by
  have h := (correction_input he u Λ p).const_add (input E p)
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall (fun n => by
    simp only [input,map_add,Prod.mk_add_mk,Pi.add_def]))

private theorem input_sub :
    Tendsto (fun n => input E (p - perturb u Λ n p)) atTop (𝓝 (input E p)) := by
  have h := (correction_input he u Λ p).const_sub (input E p)
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall (fun n => by
    simp only [input,map_sub,Prod.mk_sub_mk,Pi.sub_def]))

theorem add_output (N : R) :
    Tendsto (fun n => E (H u Λ N (p + perturb u Λ n p))) atTop (𝓝 (E (gravK N p))) := by
  have h := (H_limit he u Λ N p u Λ).const_add (E (H u Λ N p))
  have e : E (H u Λ N p) + -E (mult (normal u Λ N).U p) = E (gravK N p) := by
    rw [H_base,LinearMap.add_apply,map_add,add_assoc,add_neg_cancel,add_zero]
  rw [e] at h
  simpa only [map_add] using h

theorem sub_output (N : R) :
    Tendsto (fun n => E (gravK N (p - perturb u Λ n p))) atTop (𝓝 (E (H u Λ N p))) := by
  have h := (kinetic_limit he u Λ N p).const_sub (E (gravK N p))
  simpa only [map_sub,sub_neg_eq_add,H_base,LinearMap.add_apply,map_add] using h

theorem closure_joint :
    closure (joint E (H u Λ)) = closure (joint E gravK) := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨q,hq,rfl⟩
    exact mem_closure_of_tendsto ((input_sub he u Λ q).prodMk_nhds
      (tendsto_pi_nhds.mpr (sub_output he u Λ q))) (Eventually.of_forall fun n =>
        ⟨_,spatialKernel.sub_mem hq (perturb_spatial u Λ n q hq),rfl⟩)
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨q,hq,rfl⟩
    exact mem_closure_of_tendsto ((input_add he u Λ q).prodMk_nhds
      (tendsto_pi_nhds.mpr (add_output he u Λ q))) (Eventually.of_forall fun n =>
        ⟨_,spatialKernel.add_mem hq (perturb_spatial u Λ n q hq),rfl⟩)

theorem indistinguishable (v : Interaction) (δ : ℝ) :
    closure (joint E (H u Λ)) = closure (joint E (H v δ)) :=
  (closure_joint he u Λ).trans (closure_joint he v δ).symm

include hp in
theorem apparent (h : ∀ N, gravK N p = 0) :
    (input E p,0) ∈ closure (joint E (H u Λ)) := by
  rw [closure_joint he]
  apply subset_closure
  exact ⟨p,hp,by simp [h]; rfl⟩

#print axioms correction_input
#print axioms add_output
#print axioms sub_output
#print axioms closure_joint
#print axioms indistinguishable
#print axioms apparent
end ADM.Quantum.Invariant
