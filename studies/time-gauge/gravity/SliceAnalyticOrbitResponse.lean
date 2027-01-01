import SliceAnalyticOrbitBase
import Mathlib.Analysis.Calculus.DiffContOnCl

/-! # Analytic response of unitary orbits and its boundary jet -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : ℝ → Op E} {y : ℂ → E}

/-- For imaginary argument this is the survival amplitude of y(0). -/
def response (y : ℂ → E) (z : ℂ) : ℂ := ⟪y 0,y z⟫_ℂ

theorem response_hasDerivAt (hd : Differentiable ℂ y) (z : ℂ) :
    HasDerivAt (response y) ⟪y 0,deriv y z⟫_ℂ z :=
  (innerSL ℂ (y 0)).hasFDerivAt.comp_hasDerivAt z (hd z).hasDerivAt

theorem response_differentiable (hd : Differentiable ℂ y) : Differentiable ℂ (response y) :=
  fun z => (response_hasDerivAt hd z).differentiableAt

theorem response_diff (hd : Differentiable ℂ y) :
    DiffContOnCl ℂ (response y) {z | 0 < z.re} :=
  (response_differentiable hd).diffContOnCl

theorem response_zero (hn : ‖y 0‖ = 1) : response y 0 = 1 := by
  rw [response,inner_self_eq_norm_sq_to_K,hn]
  simp

theorem response_boundary (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z))
    (t : ℝ) : response y (t*Complex.I) = ⟪y 0,U t (y 0)⟫_ℂ := by
  rw [response,← hshift,zero_add]

theorem response_norm (hu : GroupLaw U) (hl : Lower U 0) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)) (hn : ‖y 0‖ = 1)
    {z : ℂ} (hz : 0 ≤ z.re) : ‖response y z‖ ≤ 1 := by
  refine (norm_inner_le_norm (y 0) (y z)).trans ?_
  rw [hn,one_mul]
  exact (hu.analytic_norm hl hd hshift hz).trans_eq hn

theorem response_deriv (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z))
    (x : ↥(domain U)) (hx : x.val = y 0) :
    deriv (response y) 0 = -⟪x.val,energy U x⟫_ℂ := by
  obtain ⟨w,hw,he⟩ := analytic_energy hd hshift 0
  rw [(response_hasDerivAt hd 0).deriv,show x = w from Subtype.ext (hx.trans hw.symm),
    hw,he,inner_neg_right,neg_neg]

theorem response_deriv_re (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z))
    (x : ↥(domain U)) (hx : x.val = y 0) :
    (deriv (response y) 0).re = -(⟪x.val,energy U x⟫_ℂ).re := by
  rw [response_deriv hd hshift x hx,Complex.neg_re]

theorem response_deriv_im (hu : GroupLaw U) (hd : Differentiable ℂ y)
    (hshift : ∀ z : ℂ, ∀ t : ℝ, y (z + t*Complex.I) = U t (y z)) :
    (deriv (response y) 0).im = 0 := by
  obtain ⟨x,hx,_⟩ := analytic_energy hd hshift 0
  have he : conj ⟪x.val,energy U x⟫_ℂ = ⟪x.val,energy U x⟫_ℂ :=
    (inner_conj_symm _ _).trans (hu.symmetric x x)
  have him := congrArg Complex.im he
  rw [Complex.conj_im] at him
  rw [response_deriv hd hshift x hx,Complex.neg_im]
  linarith only [him]

#print axioms response_differentiable
#print axioms response_diff
#print axioms response_zero
#print axioms response_boundary
#print axioms response_norm
#print axioms response_deriv_re
#print axioms response_deriv_im
end ADM.Slice.GroupLaw
