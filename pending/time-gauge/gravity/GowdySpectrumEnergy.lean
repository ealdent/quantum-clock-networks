import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# The Friedrichs form

Take the completion of the original operator domain in the inner product
`⟪x,(T+1-b)y⟫` for a lower bound `b`. The embedding back into the original
Hilbert space is a contraction. Its adjoint on `(T+1-b)y` is precisely the
image of `y` in the completion.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Friedrichs
open UniformSpace
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T : LinearPMap ℂ E E} {b : ℝ}

structure Data (T : LinearPMap ℂ E E) (b : ℝ) : Prop where
  dense : Dense (T.domain : Set E)
  symm : ∀ x y : T.domain, ⟪x.val,T y⟫_ℂ = ⟪T x,y.val⟫_ℂ
  lower : ∀ x : T.domain, b * ‖x.val‖^2 ≤ (⟪x.val,T x⟫_ℂ).re

def c (b : ℝ) : ℂ := ((1-b:ℝ):ℂ)

@[simp] theorem conj_c (b : ℝ) : conj (c b) = c b := Complex.conj_ofReal _

def shift (T : LinearPMap ℂ E E) (b : ℝ) : T.domain →ₗ[ℂ] E :=
  T.toFun + c b • T.domain.subtype

theorem shift_apply (x : T.domain) :
    shift T b x = T x + c b • x.val := rfl

namespace Data

variable (h : Data T b)

include h in
theorem shift_symm (x y : T.domain) :
    ⟪x.val,shift T b y⟫_ℂ = ⟪shift T b x,y.val⟫_ℂ := by
  rw [shift_apply,shift_apply,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,conj_c,h.symm]

include h in
theorem coercive (x : T.domain) :
    ‖x.val‖^2 ≤ (⟪x.val,shift T b x⟫_ℂ).re := by
  have ee : (⟪x.val,x.val⟫_ℂ).re = ‖x.val‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) x.val).symm
  rw [shift_apply,inner_add_right,inner_smul_right,Complex.add_re,c,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,ee]
  linarith [h.lower x]

/-- A separate type keeps its form norm distinct from the ambient norm. -/
def Core (_ : Data T b) := ↥T.domain

instance : AddCommGroup (Core h) := inferInstanceAs (AddCommGroup ↥T.domain)

instance : Module ℂ (Core h) := inferInstanceAs (Module ℂ ↥T.domain)

def raw : Core h ≃ₗ[ℂ] T.domain := LinearEquiv.refl ℂ ↥T.domain

def energy : InnerProductSpace.Core ℂ (Core h) where
  inner x y := ⟪(h.raw x).val,shift T b (h.raw y)⟫_ℂ
  conj_inner_symm x y := (inner_conj_symm _ _).trans (h.shift_symm _ _).symm
  re_inner_nonneg x := (sq_nonneg _).trans (h.coercive (h.raw x))
  add_left x y z := inner_add_left (h.raw x).val (h.raw y).val _
  smul_left x y r := inner_smul_left (h.raw x).val _ r
  definite x e := by
    have h0 := h.coercive (h.raw x)
    change ⟪(h.raw x).val,shift T b (h.raw x)⟫_ℂ = 0 at e
    rw [e,Complex.zero_re] at h0
    apply h.raw.injective
    rw [map_zero]
    apply Subtype.ext
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (h.raw x).val] : ‖(h.raw x).val‖ = 0)

instance : NormedAddCommGroup (Core h) :=
  letI := energy h
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (Core h) := InnerProductSpace.ofCore (energy h)

theorem core_inner (x y : Core h) :
    ⟪x,y⟫_ℂ = ⟪(h.raw x).val,shift T b (h.raw y)⟫_ℂ := rfl

theorem raw_bound (x : Core h) : ‖(h.raw x).val‖ ≤ ‖x‖ := by
  have e : ‖x‖^2 = (⟪x,x⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) x
  rw [h.core_inner] at e
  exact le_of_sq_le_sq (by rw [e]; exact h.coercive _) (norm_nonneg x)

def coreMap : Core h →L[ℂ] E :=
  (T.domain.subtype.comp h.raw.toLinearMap).mkContinuous 1 fun x => by
    rw [one_mul]
    exact h.raw_bound x

abbrev Space := Completion (Core h)

def embed : T.domain →ₗ[ℂ] h.Space :=
  Completion.toComplL.toLinearMap.comp h.raw.symm.toLinearMap

theorem embed_apply (x : T.domain) : h.embed x = (h.raw.symm x : h.Space) := rfl

theorem embed_inner (x y : T.domain) :
    ⟪h.embed x,h.embed y⟫_ℂ = ⟪x.val,shift T b y⟫_ℂ := by
  rw [h.embed_apply,h.embed_apply,Completion.inner_coe,h.core_inner,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

variable [CompleteSpace E]

def incl : h.Space →L[ℂ] E := h.coreMap.extend Completion.toComplL
  Completion.denseRange_coe (Completion.isUniformInducing_coe (Core h))

theorem incl_coe (x : Core h) : h.incl x = (h.raw x).val :=
  h.coreMap.extend_eq Completion.toComplL Completion.denseRange_coe
    (Completion.isUniformInducing_coe (Core h)) x

theorem incl_embed (x : T.domain) : h.incl (h.embed x) = x.val := by
  rw [h.embed_apply,h.incl_coe,LinearEquiv.apply_symm_apply]

theorem incl_bound (x : h.Space) : ‖h.incl x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le h.incl.continuous.norm continuous_norm
  | ih x => rw [h.incl_coe,Completion.norm_coe]; exact h.raw_bound x

theorem adjoint_shift (x : T.domain) :
    (ContinuousLinearMap.adjoint h.incl) (shift T b x) = h.embed x := by
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  induction y using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih y =>
    rw [h.incl_coe,h.embed_apply,Completion.inner_coe,h.core_inner,
       LinearEquiv.apply_symm_apply]

#print axioms embed_inner
#print axioms incl_bound
#print axioms adjoint_shift
end Data
end ADM.Gowdy.Operator.Friedrichs
