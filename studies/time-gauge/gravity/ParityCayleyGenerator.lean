import ParityCayleyDynamics
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
The strong derivative is exactly −i times the selected self-adjoint operator.
The reverse implication uses differentiation of the invariant inner product,
then the Hilbert adjoint equation. No spectral theorem is required.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000
variable {A : LinearPMap ℂ E E} {P : E ≃ₗᵢ[ℂ] E}

namespace Data
variable [CompleteSpace E] (h : Data A P)

theorem slope_change {b : ℝ} (hb : b ≠ 0) {x y u v : E}
    (hxy : (x,y) ∈ h.op.graph) (huv : (u,v) ∈ h.op.graph) :
    dist (b⁻¹ • (h.evolve b x - x)) (b⁻¹ • (h.evolve b u - u)) ≤ dist y v := by
  rw [dist_eq_norm, ← smul_sub, norm_smul,
    show h.evolve b x - x - (h.evolve b u - u) = h.evolve b (x-u) - (x-u) by
      rw [map_sub]; abel, ← dist_eq_norm]
  apply (mul_le_mul_of_nonneg_left (h.evolve_bound b (x := x-u) (y := y-v)
    (h.op.graph.sub_mem hxy huv)) (norm_nonneg _)).trans
  rw [Real.norm_eq_abs, abs_inv, inv_mul_cancel_left₀ (abs_ne_zero.mpr hb), dist_eq_norm]

theorem slope_error {b : ℝ} (hb : b ≠ 0) {x y w : E}
    (hxy : (x,y) ∈ h.op.graph) (hyw : (y,w) ∈ h.op.graph) :
    dist (b⁻¹ • (h.evolve b x - x)) ((-Complex.I) • y) ≤ |b|/2 * ‖w‖ := by
  rw [dist_eq_norm, ← inv_smul_smul₀ hb ((-Complex.I) • y), ← smul_sub, norm_smul]
  apply (mul_le_mul_of_nonneg_left (h.evolve_error b hxy hyw) (norm_nonneg _)).trans
  rw [Real.norm_eq_abs, abs_inv, ← sq_abs b]
  apply le_of_eq
  field_simp [abs_ne_zero.mpr hb]

theorem slope_limit {x y : E} (hxy : (x,y) ∈ h.op.graph) :
    Tendsto (fun b : ℝ => b⁻¹ • (h.evolve b x - x)) (𝓝[≠] 0) (𝓝 ((-Complex.I) • y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨u,v,w, huv, hvw, hyv⟩ := h.regularize hxy (show 0 < ε/3 by linarith)
  have hc : ContinuousAt (fun b : ℝ => |b|/2 * ‖w‖) 0 :=
    (continuousAt_id.abs.div_const _).mul continuousAt_const
  have he : ∀ᶠ b : ℝ in 𝓝[≠] 0, |b|/2 * ‖w‖ < ε/3 :=
    (hc.eventually_lt continuousAt_const (by simp; linarith)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he, self_mem_nhdsWithin] with b he' hb
  change b ≠ 0 at hb
  have hu := (h.slope_change hb hxy huv).trans_lt hyv
  have hm := (h.slope_error hb huv hvw).trans_lt he'
  have hf : dist ((-Complex.I) • v) ((-Complex.I) • y) < ε/3 := by
    rw [dist_comm, dist_eq_norm, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul,
      ← dist_eq_norm]
    exact hyv
  apply (dist_triangle4 _ (b⁻¹ • (h.evolve b u - u)) ((-Complex.I) • v) _).trans_lt
  linarith

theorem evolve_derivative_of_graph (t : ℝ) {x y : E} (hxy : (x,y) ∈ h.op.graph) :
    HasDerivAt (fun b : ℝ => h.evolve b x) ((-Complex.I) • h.evolve t y) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (h.slope_limit (h.evolve_graph t hxy)).congr' ?_
  filter_upwards with b
  rw [add_comm t b, h.evolve_add]

theorem evolve_derivative (t : ℝ) (x : A.domain) :
    HasDerivAt (fun b : ℝ => h.evolve b x.val) ((-Complex.I) • h.evolve t (A x)) t :=
  h.evolve_derivative_of_graph t (LinearPMap.le_graph_of_le h.extends_operator
    (A.mem_graph_iff.mpr ⟨x, rfl, rfl⟩))

theorem evolve_derivative_iff (t : ℝ) {x y : E} :
    HasDerivAt (fun b : ℝ => h.evolve b x) ((-Complex.I) • h.evolve t y) t ↔
      (x, y) ∈ h.op.graph := by
  refine ⟨fun hd => ?_, h.evolve_derivative_of_graph t⟩
  have he := LinearPMap.isSelfAdjoint_def.mp h.selfAdjoint
  rw [← he, LinearPMap.adjoint_graph_eq_graph_adjoint h.op_dense, Submodule.mem_adjoint_iff]
  intro a c hac
  have hi := HasDerivAt.inner ℂ (h.evolve_derivative_of_graph t hac) hd
  simp only [inner_smul_right, inner_smul_left, LinearIsometryEquiv.inner_map_map,
    map_neg, Complex.conj_I, neg_neg] at hi
  have hz := hi.unique (hasDerivAt_const t ⟪a,x⟫_ℂ)
  change ⟪c,x⟫_ℂ - ⟪a,y⟫_ℂ = 0
  apply (mul_eq_zero.mp (show Complex.I * (⟪c,x⟫_ℂ - ⟪a,y⟫_ℂ) = 0 from ?_)).resolve_left
    Complex.I_ne_zero
  linear_combination hz

theorem evolve_differentiable_iff (t : ℝ) (x : E) :
    DifferentiableAt ℝ (fun b : ℝ => h.evolve b x) t ↔ x ∈ h.op.domain := by
  rw [LinearPMap.mem_domain_iff]
  refine ⟨fun hd => ?_, ?_⟩
  · let d := deriv (fun b : ℝ => h.evolve b x) t
    refine ⟨(h.evolve t).symm (Complex.I • d), (h.evolve_derivative_iff t).mp ?_⟩
    rw [LinearIsometryEquiv.apply_symm_apply, smul_smul, neg_mul, Complex.I_mul_I,
      neg_neg, one_smul]
    exact hd.hasDerivAt
  · rintro ⟨y, hy⟩
    exact (h.evolve_derivative_of_graph t hy).differentiableAt

end Data

#print axioms Data.evolve_derivative
#print axioms Data.evolve_derivative_iff
#print axioms Data.evolve_differentiable_iff
end ParityCayley
