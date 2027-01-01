import SliceReductionForm

/-! # Operator norm from a bound on diagonal forms -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Reduction
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}

variable {S : Op E} {R : ℝ}

theorem cross_term (ha : IsSelfAdjoint S) (x y : E) :
    (⟪x+y,S (x+y)⟫_ℂ).re - (⟪x-y,S (x-y)⟫_ℂ).re =
      4 * (⟪S x,y⟫_ℂ).re := by
  have hu : ⟪x,S y⟫_ℂ = ⟪S x,y⟫_ℂ := (ha.isSymmetric x y).symm
  have hv : ⟪y,S x⟫_ℂ = conj ⟪S x,y⟫_ℂ := (inner_conj_symm _ _).symm
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    hu,hv,Complex.add_re,Complex.sub_re,Complex.conj_re]
  ring

theorem real_cross (ha : IsSelfAdjoint S)
    (hf : ∀ v, ‖⟪v,S v⟫_ℂ‖ ≤ R*‖v‖^2) (x y : E) :
    4 * (⟪S x,y⟫_ℂ).re ≤ 2 * R * (‖x‖^2 + ‖y‖^2) := by
  have h (z : E) := abs_le.mp ((Complex.abs_re_le_norm ⟪z,S z⟫_ℂ).trans (hf z))
  have hp := parallelogram_law_with_norm ℂ x y
  rw [← cross_term ha]
  simp only [← sq] at hp
  linarith only [(h (x+y)).2,(h (x-y)).1,congrArg (fun x : ℝ => R*x) hp]

theorem real_bound (ha : IsSelfAdjoint S) (hR : 0 < R)
    (hf : ∀ v, ‖⟪v,S v⟫_ℂ‖ ≤ R*‖v‖^2) : ‖S‖ ≤ R := by
  refine S.opNorm_le_bound hR.le fun v => ?_
  have h := real_cross ha hf ((R:ℂ) • v) (S v)
  rw [map_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    show (⟪S v,S v⟫_ℂ).re = ‖S v‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _,
    norm_smul,Complex.norm_real,Real.norm_of_nonneg hR.le] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  apply le_of_mul_le_mul_left _ hR
  linarith only [h]
#print axioms cross_term
#print axioms real_cross
#print axioms real_bound

end Reduction

end ADM.Slice
