import SliceReductionRadius

/-! # A commutator bound under exact translation reduction -/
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

theorem norm_of_skew {A B : Op E} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ v, ‖⟪v,(A*B-B*A) v⟫_ℂ‖ ≤ R*‖v‖^2) : ‖A*B-B*A‖ ≤ R := by
  have hs : IsSelfAdjoint (Complex.I • (A*B-B*A)) := by
    rw [IsSelfAdjoint,star_smul,star_sub,star_mul,star_mul,ha.star_eq,hb.star_eq,
      Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  rw [← one_mul ‖A*B-B*A‖,← Complex.norm_I,← norm_smul]
  apply le_of_forall_pos_le_add
  intro ε hε
  refine real_bound hs (by positivity) fun v => ?_
  rw [smul_apply,inner_smul_right,norm_mul,Complex.norm_I,one_mul]
  exact (hf v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (sq_nonneg _))

/-- The norm has no polarization loss. The second observable is unrestricted
apart from self-adjointness and the input bound. -/
theorem Moves.norm {A : X → Op F} {B : Op F} (q : Fixed J T) (m : Moves J T A)
    (ha : ∀ z, IsSelfAdjoint (A z)) (hb : IsSelfAdjoint B)
    {R : ℝ} (h : ∀ z, ‖A z*B-B*A z‖ ≤ R) (x : X) :
    ‖compress J (A x) * compress J B - compress J B * compress J (A x)‖ ≤ R :=
  norm_of_skew (compress_selfAdjoint J (ha x)) (compress_selfAdjoint J hb)
    ((norm_nonneg _).trans (h x)) (m.form q ha hb h x)
#print axioms norm_of_skew
#print axioms Moves.norm

end Reduction

end ADM.Slice
