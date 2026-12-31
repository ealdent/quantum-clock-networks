import SlicePacketEmbedding

/-! Spatial packets, with one Hilbert space and translation action for all radii. -/
noncomputable section
namespace ADM.Slice.Packet
open Filter Set WaveSharp
open scoped Topology Real ComplexConjugate InnerProductSpace
open LocalAction.Torus (chord chord_gt_iff chord_symm)
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 920000
variable {R : ℝ} {x y : X}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem overlap_outside (hR : 0 < R) (hu : R ≤ 1) (h : R < chord x y) (v w : E) :
    ⟪ζ E R x v,ζ E R y w⟫_ℂ = -⟪v,w⟫_ℂ := by
  rw [overlap,outside hR hu h,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]

theorem norm_sq_le (hR : 0 < R) (hu : R ≤ 1) (x : X) (v : E) :
    ‖ζ E R x v‖^2 ≤ π^3/R^3 * ‖v‖^2 := by
  rw [norm_sq hR hu,div_pow]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (sq_nonneg _)

theorem op_norm_sq (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hR : 0 < R) (hu : R ≤ 1) (x : X) : ‖ζ E R x‖^2 ≤ (π/R)^3-1 := by
  have hb : ‖ζ E R x‖ ≤ Real.sqrt (κ R x x) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun v => (synthesis_norm R x v).le)
  exact (pow_le_pow_left₀ (norm_nonneg (ζ E R x)) hb 2).trans_eq
    ((Real.sq_sqrt (κ_nonneg R x)).trans (κ_self hR hu x))

theorem ζ_continuous (R : ℝ) (v : E) : Continuous (fun x : X => ζ E R x v) := by
  simpa only [move,add_zero] using U_continuous (ζ E R 0 v)

/-- A scalar packet in a fixed separable Hilbert space. -/
def scalar (R : ℝ) (x : X) : Space ℂ := ζ ℂ R x 1

theorem scalar_separable : TopologicalSpace.SeparableSpace (Space ℂ) := separable ℂ

theorem scalar_move (R : ℝ) (d x : X) :
    U ℂ d (scalar R x) = scalar R (d+x) := move R d x 1

theorem scalar_inner (R : ℝ) (x y : X) :
    ⟪scalar R x,scalar R y⟫_ℂ = (κ R x y:ℂ) := by
  rw [scalar,scalar,overlap,inner_self_eq_norm_sq_to_K]
  simp

theorem scalar_outside (hR : 0 < R) (hu : R ≤ 1) (h : R < chord x y) :
    ⟪scalar R x,scalar R y⟫_ℂ = -1 := by
  rw [scalar_inner,outside hR hu h,Complex.ofReal_neg,Complex.ofReal_one]

theorem scalar_bound (hR : 0 < R) (hu : R ≤ 1) (x : X) :
    ‖scalar R x‖^2 ≤ π^3/R^3 := by
  simpa only [norm_one,one_pow,mul_one] using norm_sq_le hR hu x (1:ℂ)

open scoped InnerProduct

theorem adjoint_overlap (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (R : ℝ) (x y : X) :
    (ζ E R x)† ∘L (ζ E R y) = (κ R x y : ℂ) • (1 : E →L[ℂ] E) := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,overlap,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,inner_smul_right]

#print axioms adjoint_overlap
#print axioms U_fixed
#print axioms overlap_outside
#print axioms op_norm_sq
#print axioms ζ_continuous
#print axioms scalar_separable
#print axioms scalar_outside
#print axioms scalar_bound
end ADM.Slice.Packet
