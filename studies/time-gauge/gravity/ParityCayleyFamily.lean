import ParityCayleyExtension

/-!
Each real scale uses the same self-adjoint extension. The scale-dependent
Cayley equation now determines the unitary on the *whole* Hilbert space.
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

/-- The rational unitaries for a single self-adjoint extension. -/
def cayley (b : ℝ) : E ≃ₗᵢ[ℂ] E := h.promoted.unitary b

theorem cayley_of_graph (b : ℝ) {x y : E} (hg : (x, y) ∈ h.op.graph) :
    Matches (h.cayley b) b x y := by
  obtain ⟨v, hv, ha⟩ := h.op.mem_graph_iff.mp hg
  change v.val = x at hv
  change h.op v = y at ha
  subst x y
  exact h.promoted.on_graph b v

theorem cayley_iff {b : ℝ} (hb : b ≠ 0) {x y : E} :
    Matches (h.cayley b) b x y ↔ (x, y) ∈ h.op.graph := by
  refine ⟨fun hx => ?_, h.cayley_of_graph b⟩
  have he := LinearPMap.isSelfAdjoint_def.mp h.selfAdjoint
  rw [← he, LinearPMap.adjoint_graph_eq_graph_adjoint h.op_dense,
    Submodule.mem_adjoint_iff]
  intro a c hac
  exact sub_eq_zero.mpr ((h.cayley_of_graph b hac).symmetry hx hb)

theorem cayley_apply (b : ℝ) (x : h.op.domain) :
    h.cayley b (x.val - (Complex.I * (b:ℂ)) • h.op x) =
      x.val + (Complex.I * (b:ℂ)) • h.op x := h.promoted.on_graph b x

theorem cayley_extends (b : ℝ) (x : A.domain) :
    h.cayley b (x.val - (Complex.I * (b:ℂ)) • A x) =
      x.val + (Complex.I * (b:ℂ)) • A x :=
  h.cayley_of_graph b (LinearPMap.le_graph_of_le h.extends_operator
    (A.mem_graph_iff.mpr ⟨x, rfl, rfl⟩))

theorem ranges {b : ℝ} (hb : b ≠ 0) (w : E) :
    ∃ x : h.op.domain, x.val - z b • h.op x = w ∧ x.val + z b • h.op x = h.cayley b w := by
  obtain ⟨x, y, hm, h₁, h₂⟩ := decompose (h.cayley b) hb w
  obtain ⟨v, hv, ha⟩ := h.op.mem_graph_iff.mp ((h.cayley_iff hb).mp hm)
  change v.val = x at hv
  change h.op v = y at ha
  exact ⟨v, by rw [hv, ha, h₁], by rw [hv, ha, h₂]⟩

theorem onto {b : ℝ} (hb : b ≠ 0) :
    Function.Surjective (fun x : h.op.domain => x.val - (Complex.I * (b:ℂ)) • h.op x) := by
  intro w
  obtain ⟨x, hx, -⟩ := h.ranges hb w
  exact ⟨x, hx⟩

theorem cayley_one : h.cayley 1 = h.unitary 1 := by
  ext w
  obtain ⟨x, hx, hy⟩ := h.ranges one_ne_zero w
  rw [← hy, ← hx]
  exact (h.graph_matches.mp (h.graph_apply x)).symm

@[simp] theorem cayley_zero_apply (w : E) : h.cayley 0 w = w := by
  refine congrFun (Continuous.ext_on h.dense (h.cayley 0).continuous continuous_id ?_) w
  intro x hx
  simpa using h.cayley_extends 0 ⟨x, hx⟩

@[simp] theorem cayley_zero : h.cayley 0 = LinearIsometryEquiv.refl ℂ E :=
  LinearIsometryEquiv.ext h.cayley_zero_apply

@[simp] theorem cayley_neg_apply (b : ℝ) (w : E) :
    h.cayley (-b) (h.cayley b w) = w := by
  by_cases hb : b = 0
  · subst b; simp
  obtain ⟨x, hx, hy⟩ := h.ranges hb w
  have hr : Matches (h.cayley (-b)) (-b) x.val (h.op x) := h.promoted.on_graph (-b) x
  rw [Matches, z_neg, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg, hx, hy] at hr
  exact hr

theorem cayley_neg (b : ℝ) : h.cayley (-b) = (h.cayley b).symm := by
  ext w
  obtain ⟨v, rfl⟩ := (h.cayley b).surjective w
  rw [h.cayley_neg_apply, LinearIsometryEquiv.symm_apply_apply]

theorem cayley_parity (b : ℝ) (w : E) :
    h.cayley b (P w) = P (h.cayley (-b) w) := by
  have ht : h.cayley b (P (h.cayley b (h.cayley (-b) w))) = P (h.cayley (-b) w) :=
    h.promoted.twisted_inverse b _
  rw [h.cayley_neg, LinearIsometryEquiv.apply_symm_apply] at ht
  rw [h.cayley_neg]
  exact ht

end Data

#print axioms Data.cayley_iff
#print axioms Data.onto
#print axioms Data.cayley_extends
#print axioms Data.cayley_neg
#print axioms Data.cayley_parity
end ParityCayley
