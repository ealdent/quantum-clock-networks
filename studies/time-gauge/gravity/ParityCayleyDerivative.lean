import ParityCayleyContinuity
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
The infinitesimal motion at scale zero has precisely the domain of the
constructed self-adjoint operator. This uses the closed graph in the reverse
direction, rather than assuming that a derivative belongs to the domain.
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

theorem derivative_at_input (b : ℝ) {x y : E} (hg : (x, y) ∈ h.op.graph) :
    HasDerivAt (fun t : ℝ => h.cayley t (x - z b • y))
      (Complex.I • (h.cayley b y + y)) b := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h₁ : Tendsto (fun t : ℝ => h.cayley (b + t) y) (𝓝[≠] 0) (𝓝 (h.cayley b y)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [Function.comp_def, add_zero] using ((h.continuous y).comp
      (continuous_const.add continuous_id' : Continuous (fun t : ℝ => b+t))).tendsto 0
  refine ((h₁.add tendsto_const_nhds).const_smul Complex.I).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have he : ((t⁻¹ : ℝ) : ℂ) * z t = Complex.I := by
    rw [Complex.ofReal_inv, z, mul_comm Complex.I, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [h.increment _ _ hg, add_sub_cancel_left, ← Complex.coe_smul, smul_smul, he]

theorem derivative_of_graph {x y : E} (hg : (x, y) ∈ h.op.graph) :
    HasDerivAt (fun t : ℝ => h.cayley t x) ((2*Complex.I) • y) 0 := by
  simpa only [z_zero, zero_smul, sub_zero, h.cayley_zero_apply, mul_smul,
    smul_add, two_smul] using h.derivative_at_input 0 hg

theorem derivative (x : A.domain) :
    HasDerivAt (fun t : ℝ => h.cayley t x.val) ((2*Complex.I) • A x) 0 :=
  h.derivative_of_graph (LinearPMap.le_graph_of_le h.extends_operator
    (A.mem_graph_iff.mpr ⟨x, rfl, rfl⟩))

/-- Midpoint and scaled difference quotient give an exact graph point. -/
theorem midpoint {b : ℝ} (hb : b ≠ 0) (x : E) :
    ((1/2 : ℂ) • (x + h.cayley b x),
      (2 * Complex.I)⁻¹ • (b⁻¹ • (h.cayley b x - x))) ∈ h.op.graph := by
  apply (h.cayley_iff hb).mp
  have hne : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hs : z b * (2 * Complex.I)⁻¹ * ((b⁻¹ : ℝ) : ℂ) = 1/2 := by
    rw [z, Complex.ofReal_inv]
    field_simp [Complex.I_ne_zero]
  unfold Matches
  rw [← Complex.coe_smul, smul_smul, smul_smul, hs]
  rw [show (1/2:ℂ) • (x + h.cayley b x) - (1/2:ℂ) • (h.cayley b x - x) = x by module]
  module

theorem graph_of_derivative {x d : E} (hd : HasDerivAt (fun t : ℝ => h.cayley t x) d 0) :
    (x, (2*Complex.I)⁻¹ • d) ∈ h.op.graph := by
  have h₁ : Tendsto (fun t : ℝ => (1/2 : ℂ) • (x + h.cayley t x)) (𝓝[≠] 0) (𝓝 x) := by
    have ht : Tendsto (fun t : ℝ => h.cayley t x) (𝓝[≠] 0) (𝓝 x) := by
      simpa only [h.cayley_zero_apply] using
        tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) ((h.continuous x).tendsto 0)
    have hh := ((tendsto_const_nhds (x := x)).add ht).const_smul (1/2:ℂ)
    rwa [show (1/2:ℂ) • (x+x) = x by module] at hh
  have h₂ := (hasDerivAt_iff_tendsto_slope_zero.mp hd).const_smul (2*Complex.I)⁻¹
  simp only [zero_add, h.cayley_zero_apply] at h₂
  have hc : IsClosed (h.op.graph : Set (E × E)) := h.selfAdjoint.isClosed
  apply hc.mem_of_tendsto (h₁.prodMk_nhds h₂)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.midpoint ht x

theorem derivative_iff {x y : E} :
    HasDerivAt (fun t : ℝ => h.cayley t x) ((2*Complex.I) • y) 0 ↔
      (x, y) ∈ h.op.graph := by
  refine ⟨fun hd => ?_, h.derivative_of_graph⟩
  have hg := h.graph_of_derivative hd
  rwa [inv_smul_smul₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)] at hg

theorem differentiable_iff (x : E) :
    DifferentiableAt ℝ (fun t : ℝ => h.cayley t x) 0 ↔ x ∈ h.op.domain := by
  rw [LinearPMap.mem_domain_iff]
  refine ⟨fun hd => ⟨_, h.graph_of_derivative hd.hasDerivAt⟩, ?_⟩
  rintro ⟨y, hy⟩
  exact (h.derivative_of_graph hy).differentiableAt

theorem differentiable_of_ne_zero {b : ℝ} (hb : b ≠ 0) (w : E) :
    DifferentiableAt ℝ (fun t : ℝ => h.cayley t w) b := by
  obtain ⟨x, hx, -⟩ := h.ranges hb w
  rw [← hx]
  exact (h.derivative_at_input b (h.graph_apply x)).differentiableAt

end Data

#print axioms Data.derivative
#print axioms Data.derivative_iff
#print axioms Data.differentiable_iff
#print axioms Data.differentiable_of_ne_zero
end ParityCayley
