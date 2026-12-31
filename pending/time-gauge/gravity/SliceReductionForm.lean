import SliceReductionSkew

/-! # Projection preserves a commutator bound uniform in all spatial translates -/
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

variable {A : X → Op F} {B : Op F} {R : ℝ}

/-- An upper bound valid on every translate passes to the physical
commutator as a quadratic form. Only A must transform covariantly. -/
theorem Moves.form_test (q : Fixed J T) (m : Moves J T A)
    (ha : ∀ z, IsSelfAdjoint (A z)) (hb : IsSelfAdjoint B)
    (v : E) (h : ∀ z, ‖⟪J v,(A z*B-B*A z) (J v)⟫_ℂ‖ ≤ R) (x : X) :
    ‖⟪v,(compress J (A x) * compress J B - compress J B * compress J (A x)) v⟫_ℂ‖ ≤
      R := by
  let w : X → F := fun d => A d (J v)
  have hq := q.hull (w:=w) (fun d z => m d z v)
  rw [m.reduced q x 0,reduced_form J (ha 0) hb]
  change J ((J.toContinuousLinearMap†) (w 0)) ∈ skewBall (B (J v)) (R)
  refine closure_minimal (convexHull_min ?_ (skew_convex _ _)) (skew_closed _ _) hq
  rintro _ ⟨z,rfl⟩
  change ‖⟪A z (J v),B (J v)⟫_ℂ - ⟪B (J v),A z (J v)⟫_ℂ‖ ≤ _
  rw [← comm_form (ha z) hb]
  exact h z

theorem Moves.form (q : Fixed J T) (m : Moves J T A)
    (ha : ∀ z, IsSelfAdjoint (A z)) (hb : IsSelfAdjoint B)
    (h : ∀ z, ‖A z*B-B*A z‖ ≤ R) (x : X) (v : E) :
    ‖⟪v,(compress J (A x) * compress J B - compress J B * compress J (A x)) v⟫_ℂ‖ ≤
      R * ‖v‖^2 := by
  refine m.form_test q ha hb v ?_ x
  intro z
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((A z*B-B*A z).le_opNorm (J v)) (norm_nonneg _)).trans ?_
  rw [J.norm_map,← mul_assoc,mul_comm ‖v‖,mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (h z) (sq_nonneg _)
#print axioms Moves.form_test
#print axioms Moves.form

end Reduction

end ADM.Slice
