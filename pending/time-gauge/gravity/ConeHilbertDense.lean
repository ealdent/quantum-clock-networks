import ConeHilbertTrace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Completion of the selected solution space

For a C¹ potential and nonzero wave speed the global Cauchy theorem
realizes every smooth compactly supported real test as an initial trace.
Orthogonality to these tests already forces an L² vector to vanish.
-/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 850000
variable {κ v : ℝ} {U : ℝ × ℝ → ℝ}

theorem position_dense (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (κ : ℝ) :
    DenseRange (position (v := v) (U := U) (κ := κ) 0) := by
  let K := LinearMap.range (position (v := v) (U := U) (κ := κ) 0)
  have hz : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    rw [Submodule.mem_bot]
    apply Lp.ext
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 volume).symm
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp w).locallyIntegrable (by norm_num))
    intro a ha hs
    have h : ContDiff ℝ 2 (fun x => (a x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (ha.of_le (by decide))
    have h' : HasCompactSupport (fun x => (a x : ℂ)) :=
      hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    obtain ⟨f,hf⟩ := (initial_range hv hu κ _).mpr ⟨h,h'⟩
    have hh := (K.mem_orthogonal w).mp hw (position 0 f) ⟨f,rfl⟩
    rw [L2.inner_def] at hh
    refine Eq.trans ?_ hh
    apply integral_congr_ae
    filter_upwards [position_ae 0 f] with x hx
    rw [hx, show f.1 (0,x) = (a x : ℂ) from congrFun hf x,
      RCLike.inner_apply', Complex.conj_ofReal, Complex.real_smul]
  intro w
  change w ∈ closure (K : Set H)
  rw [← Submodule.topologicalClosure_coe, ← K.orthogonal_orthogonal_eq_closure, hz,
    Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

/-- The initial trace is an isometric linear embedding for the charge norm. -/
def initialIsometry (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (hk : κ ≠ 0) :
    letI := normed hk (trace_injective hv hu κ)
    letI := preHilbert hk (trace_injective hv hu κ)
    State v U κ →ₗᵢ[ℂ] H := by
  letI := normed hk (trace_injective hv hu κ)
  letI := preHilbert hk (trace_injective hv hu κ)
  refine ⟨position 0, fun f => ?_⟩
  have h : ⟪position 0 f, position 0 f⟫_ℂ = ⟪f,f⟫_ℂ :=
    (position_charge hk 0 f f).trans (inner_is_pairing hk (trace_injective hv hu κ) 0 f f).symm
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  rwa [Complex.ofReal_pow, Complex.ofReal_pow]

theorem completion (hv : v ≠ 0) (hu : ContDiff ℝ 1 U) (hk : κ ≠ 0) :
    letI := normed hk (trace_injective hv hu κ)
    letI := preHilbert hk (trace_injective hv hu κ)
    Isometry (position (v := v) (U := U) (κ := κ) 0) ∧
      DenseRange (position (v := v) (U := U) (κ := κ) 0) ∧ CompleteSpace H := by
  letI := normed hk (trace_injective hv hu κ)
  letI := preHilbert hk (trace_injective hv hu κ)
  exact ⟨(initialIsometry hv hu hk).isometry, position_dense hv hu κ, inferInstance⟩

#print axioms position_dense
#print axioms initialIsometry
#print axioms completion
end ADM.Cone.KG.Observe
