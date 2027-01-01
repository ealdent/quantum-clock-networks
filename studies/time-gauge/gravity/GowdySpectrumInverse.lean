import GowdySpectrumEnergy
/-!
# The bounded Friedrichs inverse

Write `j` for the contraction from the completed form space to the ambient
Hilbert space. It is injective. The inverse `j j*` at spectral parameter
`b-1` is bounded, positive and injective, and its range contains the
original domain.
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

theorem incl_injective : Function.Injective h.incl := by
  intro x y e
  apply ext_inner_right ℂ
  intro z
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih z =>
    change ⟪x,h.embed (h.raw z)⟫_ℂ = ⟪y,h.embed (h.raw z)⟫_ℂ
    rw [← h.adjoint_shift,ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right,e]

def inverse : E →L[ℂ] E := h.incl.comp (ContinuousLinearMap.adjoint h.incl)

theorem inverse_apply (y : E) :
    h.inverse y = h.incl (ContinuousLinearMap.adjoint h.incl y) := rfl

theorem inverse_shift (x : T.domain) : h.inverse (shift T b x) = x.val := by
  rw [h.inverse_apply,h.adjoint_shift,h.incl_embed]

theorem inverse_form (y z : E) : ⟪h.inverse y,z⟫_ℂ =
    ⟪ContinuousLinearMap.adjoint h.incl y,ContinuousLinearMap.adjoint h.incl z⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right h.incl (ContinuousLinearMap.adjoint h.incl y) z).symm

theorem inverse_symm (y z : E) : ⟪h.inverse y,z⟫_ℂ = ⟪y,h.inverse z⟫_ℂ := by
  rw [h.inverse_form,ContinuousLinearMap.adjoint_inner_left,h.inverse_apply]

theorem inverse_positive (y : E) : ‖h.inverse y‖^2 ≤ (⟪h.inverse y,y⟫_ℂ).re := by
  rw [h.inverse_form,h.inverse_apply]
  change _ ≤ RCLike.re (⟪_,_⟫_ℂ)
  rw [← norm_sq_eq_re_inner]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.incl_bound _) 2

theorem inverse_bound (y : E) : ‖h.inverse y‖ ≤ ‖y‖ := by
  have hi := (h.inverse_positive y).trans
    ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  rw [sq] at hi
  rcases (norm_nonneg (h.inverse y)).eq_or_lt with e | e
  · rw [←e]; exact norm_nonneg y
  exact (mul_le_mul_iff_right₀ e).mp hi

theorem inverse_norm : ‖h.inverse‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul]
  exact h.inverse_bound y

theorem inverse_injective : Function.Injective h.inverse := by
  intro x y e
  apply ext_inner_left ℂ
  intro z
  have hc : IsClosed {w : E | ⟪w,x⟫_ℂ = ⟪w,y⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (T.domain : Set E)) ?_ hc (h.dense z)
  intro w hw
  change ⟪w,x⟫_ℂ = ⟪w,y⟫_ℂ
  have ew : h.inverse (shift T b ⟨w,hw⟩) = w := h.inverse_shift _
  rw [← ew,h.inverse_symm,h.inverse_symm,e]

theorem inverse_dense : Dense (LinearMap.range h.inverse.toLinearMap : Set E) := by
  apply h.dense.mono
  intro z hz
  exact ⟨shift T b ⟨z,hz⟩,h.inverse_shift _⟩

/-- The range of the bounded inverse is the operator domain. -/
def param : E ≃ₗ[ℂ] LinearMap.range h.inverse.toLinearMap :=
  LinearEquiv.ofInjective h.inverse.toLinearMap h.inverse_injective

theorem param_apply (x : E) : (h.param x).val = h.inverse x := rfl

theorem param_inv (x : LinearMap.range h.inverse.toLinearMap) :
    h.inverse (h.param.symm x) = x.val := LinearEquiv.ofInjective_symm_apply _ _

#print axioms incl_injective
#print axioms inverse_positive
#print axioms inverse_norm
#print axioms inverse_injective
#print axioms inverse_dense
end Data
end ADM.Gowdy.Operator.Friedrichs
