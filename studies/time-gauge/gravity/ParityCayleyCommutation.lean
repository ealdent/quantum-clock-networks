import ParityCayley

/-!
Resolvents defined by the Cayley family preserve the full graph. In particular
the rational steps commute and their compositions preserve the graph as well.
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

theorem cayley_graph (b : ℝ) {x y : E} (hxy : (x, y) ∈ h.op.graph) :
    (h.cayley b x, h.cayley b y) ∈ h.op.graph := by
  by_cases hb : b = 0
  · simpa [hb] using hxy
  obtain ⟨u, hu, hv⟩ := h.ranges hb x
  let r := h.op u
  have h₁ : (u.val, r) ∈ h.op.graph := h.graph_apply u
  have h₂ : (r, (z b)⁻¹ • (r-y)) ∈ h.op.graph := by
    have ht := h.op.graph.smul_mem (z b)⁻¹ (h.op.graph.sub_mem h₁ hxy)
    change ((z b)⁻¹ • (u.val - x), (z b)⁻¹ • (r-y)) ∈ h.op.graph at ht
    rw [show u.val - x = z b • r by rw [← hu]; abel, inv_smul_smul₀ (z_ne hb)] at ht
    exact ht
  have h₃ := h.cayley_of_graph b h₂
  unfold Matches at h₃
  rw [smul_inv_smul₀ (z_ne hb), sub_sub_cancel] at h₃
  have h₄ : h.cayley b x = u.val + u.val - x := by
    rw [← hv, ← hu]
    abel
  rw [h₄, h₃, show r + (r-y) = r+r-y by abel]
  exact h.op.graph.sub_mem (h.op.graph.add_mem h₁ h₁) hxy

theorem commute (a b : ℝ) : Function.Commute (h.cayley a) (h.cayley b) := by
  intro w
  by_cases hb : b = 0
  · simp [hb]
  obtain ⟨x, hx, hy⟩ := h.ranges hb w
  have hm := h.cayley_of_graph b (h.cayley_graph a (h.graph_apply x))
  rw [Matches, ← map_smul, ← map_sub, ← map_add, hx, hy] at hm
  exact hm.symm

/-- The mean of the identity and the scale-one Cayley unitary has range
equal to the domain. Twice applying it produces a dense second-order core. -/
def smoothOnce (w : E) : E := (1/2:ℂ) • (w + h.cayley 1 w)

theorem smoothOnce_mem (w : E) : h.smoothOnce w ∈ h.op.domain :=
  LinearPMap.mem_domain_iff.mpr ⟨_, h.midpoint one_ne_zero w⟩

theorem smoothOnce_dense : DenseRange h.smoothOnce := by
  apply h.op_dense.mono
  intro x hx
  let v : h.op.domain := ⟨x, hx⟩
  refine ⟨input h.op 1 v, ?_⟩
  have ht := h.cayley_of_graph 1 (h.graph_apply v)
  rw [smoothOnce, input_apply]
  unfold Matches at ht
  rw [ht]
  change (1/2:ℂ) • (v.val - z 1 • h.op v + (v.val + z 1 • h.op v)) = v.val
  module

theorem smoothTwice_dense : DenseRange (h.smoothOnce ∘ h.smoothOnce) :=
  h.smoothOnce_dense.comp h.smoothOnce_dense
    ((continuous_id'.add (h.cayley 1).continuous).const_smul _)

theorem smoothTwice_graph (w : E) :
    ∃ y z, (h.smoothOnce (h.smoothOnce w), y) ∈ h.op.graph ∧ (y, z) ∈ h.op.graph := by
  obtain ⟨y, hy⟩ := LinearPMap.mem_domain_iff.mp (h.smoothOnce_mem w)
  obtain ⟨z, hz⟩ := LinearPMap.mem_domain_iff.mp (h.smoothOnce_mem y)
  exact ⟨h.smoothOnce y, z, h.op.graph.smul_mem (1/2:ℂ)
    (h.op.graph.add_mem hy (h.cayley_graph 1 hy)), hz⟩

end Data

#print axioms Data.commute
#print axioms Data.smoothTwice_graph
end ParityCayley
