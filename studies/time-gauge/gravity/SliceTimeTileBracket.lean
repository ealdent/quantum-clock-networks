import SliceTimeTileBudget
import SliceTimeTileProduct

/-! # Exact mixed commutator and vanishing same-side differences -/
noncomputable section
namespace ADM.Slice.TimeTile
open Filter Set MeasureTheory Pair
open scoped Topology Real InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1300000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G V : ℝ → Op E} {a R r t : ℝ}

theorem same_left (_g : Regular G V) (_hR : 0 < R)
    (_hr : r ∈ Icc a (a+4*R)) (_ht : t ∈ Icc a (a+4*R)) (v w : E) :
    ⟪left G V a R r v,left G V a R t w⟫_ℂ -
      ⟪left G V a R t v,left G V a R r w⟫_ℂ = 0 := by
  have l := (left_rep G V a R r).1
  have m := (left_rep G V a R t).1
  rw [sub_eq_zero,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l v,m w,m v,l w] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  by_cases hr : z.1 ≤ edge a R r <;> by_cases ht : z.1 ≤ edge a R t <;>
    simp [leftField,hr,ht]

theorem same_right (g : Regular G V) (hR : 0 < R)
    (_hr : r ∈ Icc a (a+4*R)) (_ht : t ∈ Icc a (a+4*R)) (v w : E) :
    ⟪right G V a R r v,right G V a R t w⟫_ℂ -
      ⟪right G V a R t v,right G V a R r w⟫_ℂ = 0 := by
  have l := right_rep g hR a r
  have m := right_rep g hR a t
  rw [sub_eq_zero,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [l v,m w,m v,l w] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  by_cases hr : z.2 ≤ edge a R r <;> by_cases ht : z.2 ≤ edge a R t <;>
    simp [rightField,hr,ht]

theorem mixed_skew {K : Op E} (hK : star K = -K) (hR : 0 < R) (v w : E) :
    ⟪Real.sqrt R • v,(2*Real.sqrt R)⁻¹ • K w⟫_ℂ -
      ⟪(2*Real.sqrt R)⁻¹ • K v,Real.sqrt R • w⟫_ℂ = ⟪v,K w⟫_ℂ := by
  have hs : ⟪K v,w⟫_ℂ = -⟪v,K w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      hK,ContinuousLinearMap.neg_apply,inner_neg_right]
  rw [inner_smul_left_eq_smul,inner_smul_right_eq_smul,inner_smul_right_eq_smul,
    inner_smul_left_eq_smul,hs,smul_neg,smul_neg,sub_neg_eq_add,← two_smul ℝ,
    smul_smul,smul_inv_smul₀ (by positivity : 2 * Real.sqrt R ≠ 0)]

theorem mixed_field (g : Regular G V) (hR : 0 < R) (a r t : ℝ) (v w : E) (z : ℝ × ℝ) :
    ⟪leftField G V a R r z v,rightField G V a R t z w⟫_ℂ -
      ⟪rightField G V a R t z v,leftField G V a R r z w⟫_ℂ =
      ⟪v,(cut G V a R r z.1 * cut G V a R t z.2 -
        cut G V a R t z.2 * cut G V a R r z.1) w⟫_ℂ := by
  by_cases hr : z.1 ≤ edge a R r
  · by_cases ht : z.2 ≤ edge a R t
    · simp only [leftField,rightField,cut,if_pos hr,if_pos ht,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply]
      exact mixed_skew (kernel_skew g a R z) hR v w
    · simp [rightField,cut,ht]
  · simp [leftField,cut,hr]

/-- Exact identity for all test vectors, including noncoincident times. -/
theorem cross (g : Regular G V) (hR : 0 < R)
    (hr : r ∈ Icc a (a+4*R)) (ht : t ∈ Icc a (a+4*R)) (v w : E) :
    ⟪left G V a R r v,right G V a R t w⟫_ℂ -
      ⟪right G V a R t v,left G V a R r w⟫_ℂ =
      ⟪v,(G r * G t - G t * G r) w⟫_ℂ := by
  have l := (left_rep G V a R r).1
  have m := right_rep g hR a t
  rw [L2.inner_def,L2.inner_def,
    ← integral_sub (L2.integrable_inner (𝕜:=ℂ) _ _) (L2.integrable_inner (𝕜:=ℂ) _ _),
    ← integral_bracket g hR hr ht v w]
  apply integral_congr_ae
  filter_upwards [l v,m w,m v,l w] with z h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  exact mixed_field g hR a r t v w z

#print axioms same_left
#print axioms same_right
#print axioms cross
end ADM.Slice.TimeTile
