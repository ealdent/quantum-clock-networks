import GravJointRateGraph

/-! # Vanishing of both deficiency spaces

A vector orthogonal to one shifted range has, against each monomial
in θ, a variance amplitude with a non-real eigenvalue of the closed
one-coordinate generator. The self-adjoint one-coordinate graph rules
this out. Totality in θ leaves no residual deficiency vector.
-/

noncomputable section
namespace ADM.Quantum.GravJoint.Rate
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae evolution evolution_ae factor corrected)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open GravStationary (Test lift lift_induction physical conjugate conjugate_at physical_lift
  real_ext at_monomial universal universal_eval)
open HalfFock.Dilation (physicalCore physicalGraph physical_generator physical_selfadjoint)
open Stationary (Critical)
open ProfileScale (coefficient)
variable (u : Interaction) (r : Critical u)

theorem component_right (w x : Weighted) (z : Space) :
    ⟪x,component w z⟫_ℂ = ⟪tensor x w,z⟫_ℂ := by
  rw [← inner_conj_symm,component_inner,inner_conj_symm]

variable {a : ℂ}

private theorem no_defect (ha : conj a = -a) (ha2 : a*a = -1) (c : Weighted)
    (h : ∀ x y, (x,y) ∈ physicalGraph (3/2) → ⟪x,c⟫_ℂ + (-a)*⟪y,c⟫_ℂ = 0) :
    c = 0 := by
  have ha0 : a ≠ 0 := fun he => by simp [he] at ha2
  have adj (x y) (hk : (x,y) ∈ physicalGraph (3/2)) :
      ⟪x,(-a) • c⟫_ℂ = ⟪y,c⟫_ℂ := by
    rw [inner_smul_right]
    linear_combination (-a) * h x y hk - ⟪y,c⟫_ℂ * ha2
  have e := adj c ((-a) • c) ((physical_selfadjoint (c:=3/2) (by norm_num) _ _).mpr adj)
  rw [inner_smul_right,inner_smul_left,map_neg,ha,neg_neg] at e
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  apply (mul_eq_zero.mp (show a * ⟪c,c⟫_ℂ = 0 from ?_)).resolve_left ha0
  linear_combination (-1/2:ℂ) * e

theorem shifted_total (ha : conj a = -a) (ha2 : a*a = -1) (z : Space)
    (h : ∀ x y, (x,y) ∈ graph u r → ⟪x + a • y,z⟫_ℂ = 0) : z = 0 := by
  apply monomials_total
  intro m n
  have hz : component (WJ (X^n)) z = 0 := by
    apply no_defect ha ha2
    intro x y hg
    have e := h _ _ (graph_tensor u r x y hg n)
    rw [inner_add_left,inner_smul_left,ha] at e
    rw [component_right,component_right,e]
  rw [J_monomial,← component_inner,hz,inner_zero_left]

theorem shifted_norm (ha : conj a = -a) (ha2 : a*a = -1) {x y : Space}
    (h : (x,y) ∈ graph u r) :
    ‖x + a • y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  have e : ⟪x+a • y,x+a • y⟫_ℂ = ⟪x,x⟫_ℂ + ⟪y,y⟫_ℂ := by
    simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,ha,
      graph_symmetric u r h h]
    linear_combination -⟪y,y⟫_ℂ * ha2
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at e
  exact e

def shifted (a : ℂ) : (graph u r) →L[ℂ] Space :=
  ((ContinuousLinearMap.fst ℂ Space Space) + a • (ContinuousLinearMap.snd ℂ Space Space)).comp
    (graph u r).subtypeL

theorem shifted_surjective (ha : conj a = -a) (ha2 : a*a = -1) :
    Function.Surjective (shifted u r a) := by
  let K := LinearMap.range (shifted u r a).toLinearMap
  have he : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    rw [Submodule.mem_bot]
    apply shifted_total u r ha ha2 z
    intro x y h
    exact (K.mem_orthogonal z).mp hz _ ⟨⟨(x,y),h⟩,rfl⟩
  have haL : AntilipschitzWith 1 (shifted u r a) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    rintro ⟨⟨x,y⟩,h⟩
    change max ‖x‖ ‖y‖ ≤ 1 * ‖x + a • y‖
    rw [one_mul]
    apply max_le
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [shifted_norm u r ha ha2 h]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [shifted_norm u r ha ha2 h]
      exact le_add_of_nonneg_left (sq_nonneg _)
  haveI : CompleteSpace ↥(graph u r) := by unfold graph; infer_instance
  have hc : IsClosed (K : Set Space) := haL.isClosed_range (shifted u r a).uniformContinuous
  intro z
  change z ∈ (K : Set Space)
  rw [← hc.closure_eq,← Submodule.topologicalClosure_coe,← K.orthogonal_orthogonal_eq_closure,
    he,Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

#print axioms shifted_total
#print axioms shifted_norm
#print axioms shifted_surjective
end ADM.Quantum.GravJoint.Rate
