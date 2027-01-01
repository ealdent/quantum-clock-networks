import ParityCayleyFamily

/-!
Strong continuity of the rational family at every real parameter. On an
input of the form `x - i b y` from the extended graph, the increment away
from `b` has an exact formula and a Lipschitz bound independent of the step.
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

theorem increment (a b : ℝ) {x y : E} (hg : (x, y) ∈ h.op.graph) :
    h.cayley a (x - z b • y) - h.cayley b (x - z b • y) =
      z (a-b) • (h.cayley a y + y) := by
  have ha := h.cayley_of_graph a hg
  have hb := h.cayley_of_graph b hg
  unfold Matches at ha hb
  rw [map_sub, map_smul] at ha
  rw [hb, map_sub, map_smul, sub_eq_iff_eq_add.mp ha,
    show z (a-b) = z a - z b by simp [z, mul_sub], sub_smul, smul_add, smul_add]
  abel

theorem increment_bound (a b : ℝ) {x y : E} (hg : (x, y) ∈ h.op.graph) :
    dist (h.cayley a (x - z b • y)) (h.cayley b (x - z b • y)) ≤
      |a-b| * (2 * ‖y‖) := by
  rw [dist_eq_norm, h.increment a b hg, norm_smul, z, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (norm_add_le _ _).trans (by rw [(h.cayley a).norm_map, two_mul])

theorem dense_input (b : ℝ) : DenseRange (input h.op b) := by
  by_cases hb : b = 0
  · subst b
    exact h.op_dense.mono (by
      intro x hx
      exact ⟨⟨x, hx⟩, by simp [input_apply]⟩)
  exact (h.onto hb).denseRange

/-- Strong continuity includes zero, where graph inputs need only be dense. -/
theorem continuous (w : E) : Continuous (fun b : ℝ => h.cayley b w) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (h.dense_input b w) (ε/3)
    (by linarith)
  have ht : ContinuousAt (fun a : ℝ => |a-b| * (2 * ‖h.op x‖)) b :=
    ((continuousAt_id.sub continuousAt_const).abs).mul continuousAt_const
  have hlt : ∀ᶠ a in 𝓝 b, |a-b| * (2 * ‖h.op x‖) < ε/3 :=
    ht.eventually_lt continuousAt_const (by simp; linarith)
  filter_upwards [hlt] with a ha
  let u := input h.op b x
  have hu : dist w u < ε/3 := hx
  have hv : dist (h.cayley a u) (h.cayley b u) < ε/3 :=
    (h.increment_bound a b (h.graph_apply x)).trans_lt ha
  apply (dist_triangle4 _ (h.cayley a u) (h.cayley b u) _).trans_lt
  rw [(h.cayley a).isometry.dist_eq, (h.cayley b).isometry.dist_eq, dist_comm u w]
  linarith

end Data

#print axioms Data.continuous
end ParityCayley
