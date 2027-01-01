import SliceBranchPinchMix
import SliceBranchCoherentBase

/-! # Nearly separated projection arms and their normalized phases -/
noncomputable section
namespace ADM.Slice.Branch.Coherent
open Pair
open scoped Topology InnerProductSpace InnerProduct ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P A L : Op E} {x y u v : E} {ε : ℝ}

theorem cross (hP : IsStarProjection P) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) (L : Op E) :
    ‖⟪x,L y⟫_ℂ‖ ≤ 2*‖L‖*ε + ‖L*P-P*L‖ := by
  have hs : ⟪P x,L y⟫_ℂ = ⟪x,P (L y)⟫_ℂ := hP.isSelfAdjoint.isSymmetric _ _
  have he : ⟪x,L y⟫_ℂ = (⟪x-P x,L y⟫_ℂ + ⟪x,L (P y)⟫_ℂ) - ⟪x,(L*P-P*L) y⟫_ℂ := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,inner_sub_left,inner_sub_right,hs]
    abel
  have ha : ‖⟪x-P x,L y⟫_ℂ‖ ≤ ‖L‖*ε := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_sub_rev,mul_comm]
    exact mul_le_mul (L.unit_le_opNorm y hy.le) hp (norm_nonneg _) (norm_nonneg _)
  have hb : ‖⟪x,L (P y)⟫_ℂ‖ ≤ ‖L‖*ε := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hx,one_mul]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  have hc : ‖⟪x,(L*P-P*L) y⟫_ℂ‖ ≤ ‖L*P-P*L‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hx,one_mul]
    exact (L*P-P*L).unit_le_opNorm y hy.le
  rw [he,mul_assoc,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)

theorem reverse_cross (hP : IsStarProjection P) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) (L : Op E) :
    ‖⟪y,L x⟫_ℂ‖ ≤ 2*‖L‖*ε + ‖L*P-P*L‖ := by
  have hn' : ‖(1-P) y - y‖ ≤ ε := by rwa [← other_distance,sub_sub_cancel]
  have he := cross hP.one_sub hy hx hn' ((other_distance P x).trans_le hp) L
  rwa [show L*(1-P)-(1-P)*L = -(L*P-P*L) by rw [mul_sub,sub_mul,mul_one,one_mul]; abel,
    norm_neg] at he

theorem arm_overlap (hP : IsStarProjection P) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) : ‖⟪x,y⟫_ℂ‖ ≤ 2*ε := by
  have hi : ‖(1 : Op E)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [ContinuousLinearMap.one_apply,one_mul]
  have he := cross hP hx hy hp hn 1
  rw [one_mul,mul_one,sub_self,norm_zero,add_zero,ContinuousLinearMap.one_apply] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hi)
    ((norm_nonneg _).trans hp))

omit [CompleteSpace E] in
theorem sizes (hx : ‖x‖=1) (hy : ‖y‖=1) (ho : ‖⟪x,y⟫_ℂ‖ ≤ 2*ε) :
    |2-‖x+y‖^2| ≤ 4*ε ∧ |2-‖x-y‖^2| ≤ 4*ε := by
  have he := abs_le.mp ((Complex.abs_re_le_norm _).trans ho)
  rw [norm_add_sq (𝕜:=ℂ),norm_sub_sq (𝕜:=ℂ),hx,hy,RCLike.re_to_complex]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [he.1,he.2]

omit [CompleteSpace E] in
theorem unit_phases (hx : ‖x‖=1) (hy : ‖y‖=1) (ho : ‖⟪x,y⟫_ℂ‖ ≤ 2*ε)
    (he : ε ≤ 1/4) :
    ‖plus x y‖ = 1 ∧ ‖minus x y‖ = 1 ∧ ‖⟪plus x y,minus x y⟫_ℂ‖ ≤ 4*ε := by
  have sz := sizes hx hy ho
  have hu : 1 ≤ ‖x+y‖ :=
    (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by linarith only [(abs_le.mp sz.1).2,he])
  have hv : 1 ≤ ‖x-y‖ :=
    (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp (by linarith only [(abs_le.mp sz.2).2,he])
  refine ⟨normalized_unit (norm_pos_iff.mp (zero_lt_one.trans_le hu)),
    normalized_unit (norm_pos_iff.mp (zero_lt_one.trans_le hv)),?_⟩
  have hxy : ‖⟪x+y,x-y⟫_ℂ‖ ≤ 4*ε := by
    have hi : ⟪x+y,x-y⟫_ℂ = ⟪y,x⟫_ℂ - ⟪x,y⟫_ℂ := by
      rw [inner_add_left,inner_sub_right,inner_sub_right,inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K,hx,hy]
      abel
    rw [hi]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inner_symm (𝕜:=ℂ) y x]
    linarith only [ho]
  rw [plus,minus,normalized,normalized,inner_smul_left,inner_smul_right,norm_mul,norm_mul,
    Complex.norm_conj,norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),Real.norm_of_nonneg (norm_nonneg _)]
  refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hu)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hv)).trans hxy

#print axioms cross
#print axioms reverse_cross
#print axioms arm_overlap
#print axioms unit_phases
end ADM.Slice.Branch.Coherent
