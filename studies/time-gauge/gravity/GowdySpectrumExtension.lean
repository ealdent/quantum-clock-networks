import GowdySpectrumInverse

/-!
# Self-adjointness of the Friedrichs extension

The graph is characterized both by the bounded inverse and by the closed
form. The proof that the adjoint cannot have a larger graph tests its
defining equation against all images of the bounded inverse.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Friedrichs
open UniformSpace
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T : LinearPMap ℂ E E} {b : ℝ}
namespace Data
variable [CompleteSpace E] (h : Data T b)

/-- The operator associated to the completed energy form. -/
def op : LinearPMap ℂ E E :=
  ⟨LinearMap.range h.inverse.toLinearMap,
   h.param.symm.toLinearMap - c b • (LinearMap.range h.inverse.toLinearMap).subtype⟩

theorem domain : h.op.domain = LinearMap.range h.inverse.toLinearMap := rfl

theorem op_apply (x : h.op.domain) : h.op x = h.param.symm x - c b • x.val := rfl

theorem op_param (x : E) : h.op (h.param x) = x - c b • h.inverse x := by
  rw [h.op_apply,LinearEquiv.symm_apply_apply,h.param_apply]

theorem dense_domain : Dense (h.op.domain : Set E) := h.inverse_dense

theorem op_inverse (x : h.op.domain) :
    h.inverse (h.op x + c b • x.val) = x.val := by
  rw [h.op_apply,sub_add_cancel,h.param_inv]

theorem graph_iff (x y : E) :
    (x,y) ∈ h.op.graph ↔ h.inverse (y + c b • x) = x := by
  rw [LinearPMap.mem_graph_iff]
  change (∃ z : h.op.domain, z.val = x ∧ h.op z = y) ↔ _
  constructor
  · rintro ⟨z,rfl,rfl⟩
    exact h.op_inverse z
  · intro e
    refine ⟨h.param (y + c b • x),e,?_⟩
    rw [h.op_param,e,add_sub_cancel_right]

theorem extends_operator : T ≤ h.op := by
  apply LinearPMap.le_of_le_graph
  rintro ⟨x,y⟩ hx
  rw [h.graph_iff]
  obtain ⟨z,ex,ey⟩ := T.mem_graph_iff.mp hx
  change z.val = x at ex
  change T z = y at ey
  rw [←ex,←ey,←shift_apply,h.inverse_shift]

theorem form_graph (x y : E) :
    (x,y) ∈ h.op.graph ↔ ∃ u : h.Space, h.incl u = x ∧
      ∀ v : h.Space, ⟪v,u⟫_ℂ = ⟪h.incl v,y + c b • x⟫_ℂ := by
  rw [h.graph_iff,h.inverse_apply]
  constructor
  · exact fun e => ⟨_,e,fun v => ContinuousLinearMap.adjoint_inner_right _ v _⟩
  · rintro ⟨u,hu,e⟩
    have eq : u = ContinuousLinearMap.adjoint h.incl (y + c b • x) := by
      apply ext_inner_left ℂ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_right,e]
    rw [←eq,hu]

theorem op_lower (x : h.op.domain) :
    b * ‖x.val‖^2 ≤ (⟪x.val,h.op x⟫_ℂ).re := by
  have e := h.inverse_positive (h.op x + c b • x.val)
  have ee : (⟪x.val,x.val⟫_ℂ).re = ‖x.val‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) x.val).symm
  rw [h.op_inverse,inner_add_right,inner_smul_right,Complex.add_re,c,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,ee] at e
  linarith

theorem op_symmetric : h.op.IsFormalAdjoint h.op := by
  intro x y
  have e := h.inverse_symm (h.op x + c b • x.val) (h.op y + c b • y.val)
  rw [h.op_inverse,h.op_inverse,inner_add_right,inner_add_left,inner_smul_right,
    inner_smul_left,conj_c] at e
  exact add_right_cancel e.symm

theorem op_selfAdjoint : IsSelfAdjoint h.op := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (h.op_symmetric.le_adjoint h.dense_domain)
  apply LinearPMap.le_of_le_graph
  rintro ⟨x,y⟩ hx
  obtain ⟨z,ex,ey⟩ := h.op.adjoint.mem_graph_iff.mp hx
  change z.val = x at ex
  change h.op.adjoint z = y at ey
  rw [h.graph_iff,←ex,←ey]
  apply ext_inner_right ℂ
  intro w
  have e := LinearPMap.adjoint_isFormalAdjoint h.dense_domain z (h.param w)
  rw [h.param_apply,h.op_param,inner_sub_right,inner_smul_right] at e
  rw [h.inverse_symm,inner_add_left,inner_smul_left,conj_c,e,sub_add_cancel]

theorem op_closed : h.op.IsClosed := h.op_selfAdjoint.isClosed

#print axioms graph_iff
#print axioms form_graph
#print axioms extends_operator
#print axioms op_lower
#print axioms op_selfAdjoint
#print axioms op_closed
end Data
end ADM.Gowdy.Operator.Friedrichs
