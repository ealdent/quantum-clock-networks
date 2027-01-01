import GowdyVolumeUVLocalJacobi

/-! # Invariant dense domain for the Jacobi equation -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

variable {w a b : ℝ} {f g : ℝ → Oscillator} {x : Oscillator}

theorem JacobiAt.zero (w b : ℝ) : JacobiAt w (fun _ => 0) b := by
  refine ⟨0,hasDerivAt_const b 0,fun j => ?_⟩
  simp [jacobi]

theorem JacobiAt.add (hf : JacobiAt w f b) (hg : JacobiAt w g b) :
    JacobiAt w (fun t => f t + g t) b := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  refine ⟨u+v,hu.add hv,fun j => ?_⟩
  simp only [lp.coeFn_add,Pi.add_apply,he,hv',jacobi]
  ring

theorem JacobiAt.smul (hf : JacobiAt w f b) (c : ℂ) :
    JacobiAt w (fun t => c • f t) b := by
  obtain ⟨u,hu,he⟩ := hf
  refine ⟨c • u,hu.const_smul c,fun j => ?_⟩
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,he,jacobi]
  ring

theorem localOp_mem_span (w a b : ℝ) (hx : x ∈ Submodule.span ℂ (Set.range ray)) :
    localOp w a b x ∈ Submodule.span ℂ (Set.range ray) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,rfl⟩ := hx
    rw [localOp_ray]
    exact Submodule.subset_span (Set.mem_range_self _)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

theorem localOp_mem_span_iff (w a b : ℝ) (x : Oscillator) :
    localOp w a b x ∈ Submodule.span ℂ (Set.range ray) ↔
      x ∈ Submodule.span ℂ (Set.range ray) := by
  refine ⟨fun hx => ?_,localOp_mem_span w a b⟩
  simpa only [localOp_comp,localOp_self] using localOp_mem_span w b a hx

theorem localOp_jacobi (w a b : ℝ) (hx : x ∈ Submodule.span ℂ (Set.range ray)) :
    JacobiAt w (fun t => localOp w a t x) b := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨z,rfl⟩ := hx; exact localOp_ray_jacobi w a b z
  | zero => simp only [map_zero]; exact JacobiAt.zero w b
  | add u v _ _ hu hv => simp only [map_add]; exact hu.add hv
  | smul c u _ hu => simp only [map_smul]; exact hu.smul c

theorem localOp_deriv (w a b : ℝ) (hx : x ∈ Submodule.span ℂ (Set.range ray)) :
    HasDerivAt (fun t => localOp w a t x)
      (∑' j : ℕ, jacobi w b (localOp w a b x) j • ket j) b :=
  (localOp_jacobi w a b hx).strong

#print axioms JacobiAt.zero
#print axioms JacobiAt.add
#print axioms JacobiAt.smul
#print axioms localOp_mem_span
#print axioms localOp_mem_span_iff
#print axioms localOp_jacobi
#print axioms localOp_deriv

end ADM.Gowdy.VolumeUV
