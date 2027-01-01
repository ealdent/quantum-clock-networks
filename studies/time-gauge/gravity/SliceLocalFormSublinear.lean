import SliceLocalFormBudget

/-! # Sublinear growth and honest point fields -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalForm
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
open Reduction TopologicalSpace
variable {S : Set ℝ} {r : ℝ} {U : Set E}
variable {u v : E} {w : X → F} {b : F} {L d c ε η K : ℝ}
variable {G : ℝ → Op E} {W : ℝ → ℝ → X → E → F}

/-- Small-o growth may have an unrelated convergence rate for every input
and time. Zero vectors are ignored, even for a nonlinear family of outputs. -/
theorem countable_sublinear (hU : Dense U) (hu : IsSeparable U)
    (ha : ∀ t, IsSelfAdjoint (G t)) (q : Fixed J T)
    (hl : ∀ v ∈ U, LocalOn J T G W L (ε*‖v‖^2) (η*‖v‖^2) S v)
    (hf : ∀ r ∈ S, Fast G c r) (hL : 0 < L) (hε : 0 ≤ ε)
    (hc : 0 ≤ c) (hfee : ε + η < c)
    (hs : ∀ r ∈ S, ∀ v ∈ U, v ≠ 0 →
      Tendsto (fun d : ℝ => d*‖W r d 0 v‖) (𝓝[>] 0) (𝓝 0)) :
    S.Countable := by
  let K := Real.sqrt ((c-(ε+η))/(2*(4*π*L)^3))
  have hp := sub_pos.mpr hfee
  have hK : 0 < K := by unfold K; positivity
  have hk : 2*(4*π*L)^3*K^2 + ε + η ≤ c := by
    unfold K
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
    linarith
  apply (countable_budget hU hu ha q hl hL hε hc hk).mono
  intro r hr
  refine ⟨hr,hf r hr,?_⟩
  intro v hv hn
  exact (hs r hr v hv hn).eventually (ge_mem_nhds (mul_pos hK (norm_pos_iff.mpr hn)))

omit [CompleteSpace E] [CompleteSpace F] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [InnerProductSpace ℂ F] in
theorem point_sublinear (W : ℝ → X → E → F) (r : ℝ) (v : E) :
    Tendsto (fun d : ℝ => d*‖W r 0 v‖) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    ((show Continuous (fun d : ℝ => d*‖W r 0 v‖) by fun_prop).tendsto 0) (s:=Ioi 0))
#print axioms countable_sublinear
#print axioms point_sublinear

end LocalForm

end ADM.Slice
