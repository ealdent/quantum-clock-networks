import KernelNorm
import KernelNormMotion

/-! # Uniform operator-norm convergence in the strengthened domain -/
noncomputable section
namespace ADM.Quantum.KernelNorm
open TorusSpace Wheeler MeasureTheory Filter HJ.Oscillation KernelTrace
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 920000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)
  (u : Interaction) (Λ : ℝ) (N : R)

private theorem compare {r : ℝ} (hr : 0 < r) {d e : Point}
    (h : ∀ (z : Q) (p : Wave), ‖splitNormal N z u Λ d p - splitNormal N z u Λ e p‖^2 ≤
      r * weight u Λ N z * energy z p) (p : Wave) :
    ‖(split s u Λ N d - split s u Λ N e) (embed s p)‖^2 ≤
      r * factor s u Λ N * ‖embed s p‖^2 := by
  rw [ContinuousLinearMap.sub_apply,split_embed,split_embed,embed_norm]
  let a := output s u Λ N d p
  let b := output s u Λ N e p
  let g := fun w => splitNormal N (s.q w) u Λ d p - splitNormal N (s.q w) u Λ e p
  have hg : ⇑(a - b) =ᵐ[μ] g := by
    filter_upwards [Lp.coeFn_sub a b,output_ae s u Λ N d p,output_ae s u Λ N e p]
      with w h₁ h₂ h₃
    exact h₁.trans (congrArg₂ (· - ·) h₂ h₃)
  have hm : MemLp g 2 μ := (split_mem s u Λ N d p).sub (split_mem s u Λ N e p)
  rw [norm_identity _ _ hg,cost,← integral_const_mul]
  apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm hm.1).mp hm)
    ((integrable_energy s p).const_mul _)
  filter_upwards [(weight_bounded s u Λ N).choose_spec.2] with w hw
  exact (h (s.q w) p).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hr.le)
    (energy_nonneg _ _))

/-- A single neighborhood works across all lapse choices and interactions.
Their only cost in this estimate is the original graph factor. -/
theorem op_motion {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t : Point in 𝓝 0, ∀ (e : Point) (u : Interaction) (Λ : ℝ) (N : R),
      ‖split s u Λ N (e-t) - split s u Λ N e‖ ≤ Real.sqrt (r * factor s u Λ N) := by
  filter_upwards [common_motion hr] with t ht
  intro e v l k
  let A := split s v l k (e-t) - split s v l k e
  refine A.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  refine (dense s).induction_on x (isClosed_le A.continuous.norm
    (continuous_const.mul continuous_norm)) ?_
  intro p
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt (mul_pos hr (factor_pos s v l k)).le]
  exact compare s v l k hr (ht e v l k) p

theorem split_norm_uniform : UniformContinuous (split s u Λ N) := by
  refine (Metric.uniformContinuous_iff (f := split s u Λ N)).mpr fun ε hε => ?_
  let r := (ε/2)^2 / factor s u Λ N
  have hr : 0 < r := div_pos (sq_pos_of_pos (half_pos hε)) (factor_pos s u Λ N)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (op_motion s hr)
  refine ⟨δ,hδ,fun {d e} hde => ?_⟩
  have he : dist (e-d) 0 < δ := by rw [dist_zero_right,← dist_eq_norm,dist_comm]; exact hde
  have m := h he e u Λ N
  rw [sub_sub_cancel,show r * factor s u Λ N = (ε/2)^2 from
    div_mul_cancel₀ _ (factor_pos s u Λ N).ne',Real.sqrt_sq (half_pos hε).le] at m
  exact (dist_eq_norm (split s u Λ N d) (split s u Λ N e)).trans_lt (m.trans_lt (half_lt_self hε))

theorem operator_limit :
    Tendsto (split s u Λ N) (𝓝 0) (𝓝 (normal s u Λ N)) :=
  (split_norm_uniform s u Λ N).continuous.continuousAt (x := 0)

#print axioms op_motion
#print axioms split_norm_uniform
#print axioms operator_limit
end ADM.Quantum.KernelNorm
