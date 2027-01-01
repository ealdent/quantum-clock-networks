import SliceBranchPinchEstimate

/-! # Two classical values and one initial sector decomposition -/
noncomputable section
namespace ADM.Slice.Branch.Tensor
open Pair
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P A : Op E} {x y : E} {ε : ℝ}

/-- A single projection tags both classical values before the propagation. -/
def diagonal (P : Op E) (r s : ℝ) : Op E := (r : ℂ) • P + (s : ℂ) • (1-P)

theorem left (P : Op E) (r s : ℝ) (x : E) :
    ‖diagonal P r s x - (r:ℂ) • x‖ = |r-s| * ‖P x - x‖ := by
  have he : diagonal P r s x - (r:ℂ) • x = ((r-s:ℝ):ℂ) • (P x - x) := by
    simp only [diagonal,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,Complex.ofReal_sub,
      sub_smul,smul_sub]
    abel
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]

theorem right (P : Op E) (r s : ℝ) (y : E) :
    ‖diagonal P r s y - (s:ℂ) • y‖ = |r-s| * ‖P y‖ := by
  have he : diagonal P r s y - (s:ℂ) • y = ((r-s:ℝ):ℂ) • P y := by
    simp only [diagonal,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,Complex.ofReal_sub,
      sub_smul,smul_sub]
    abel
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]

private theorem amplitude (hc : ∀ v, ‖P v‖ ≤ ‖v‖) (hx : ‖x‖ = 1)
    (hl : ‖P x - x‖ ≤ 1/4) (hr : ‖P y‖ ≤ 1/4) (α β : ℂ) :
    ‖α‖ ≤ (1/4) * (‖α‖ + ‖β‖) + ‖α • x + β • y‖ := by
  have h₁ : ‖P (α • x + β • y) - α • x‖ ≤ (1/4) * (‖α‖ + ‖β‖) := by
    rw [map_add,map_smul,map_smul,add_sub_right_comm,← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,mul_add,mul_comm (1/4:ℝ),mul_comm (1/4:ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have h := norm_le_norm_sub_add (α • x) (P (α • x + β • y))
  rw [norm_smul,hx,mul_one,norm_sub_rev] at h
  exact h.trans (add_le_add h₁ (hc _))

/-- Good separation controls the condition number of the two-packet
basis. In particular the estimate is uniform even when phases vary with h. -/
theorem coefficient_bound [CompleteSpace E] (hp : IsStarProjection P)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hl : ‖P x - x‖ ≤ 1/4) (hr : ‖P y‖ ≤ 1/4)
    (α β : ℂ) : ‖α‖ + ‖β‖ ≤ 4 * ‖α • x + β • y‖ := by
  have ha := amplitude (projection_contract hp.isSelfAdjoint hp.isIdempotentElem) hx hl hr α β
  have hl' : ‖(1-P) y - y‖ ≤ 1/4 := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,sub_right_comm,sub_self,
      zero_sub,norm_neg]
    exact hr
  have hr' : ‖(1-P) x‖ ≤ 1/4 := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,norm_sub_rev]
    exact hl
  have hb := amplitude (projection_contract (other_self hp.isSelfAdjoint)
    (other_idem hp.isIdempotentElem)) hy hl' hr' β α
  rw [add_comm (β • y)] at hb
  linarith only [ha,hb]

/-- Upgrade a residual on each input to the normalized input plane. -/
theorem plane [CompleteSpace E] (hp : IsStarProjection P)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hl : ‖P x - x‖ ≤ 1/4) (hr : ‖P y‖ ≤ 1/4)
    (ha : ‖A x‖ ≤ ε) (hb : ‖A y‖ ≤ ε) (α β : ℂ) :
    ‖A (normalized (α • x + β • y))‖ ≤ 4 * ε := by
  have he : 0 ≤ ε := (norm_nonneg _).trans ha
  let v := α • x + β • y
  have h : ‖A v‖ ≤ ‖v‖ * (4*ε) := by
    dsimp only [v]
    rw [map_add,map_smul,map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul]
    refine (add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))).trans ?_
    rw [← add_mul]
    exact (mul_le_mul_of_nonneg_right (coefficient_bound hp hx hy hl hr α β) he).trans_eq (by ring)
  change ‖A (normalized v)‖ ≤ _
  by_cases hz : v = 0
  · simp [normalized,hz,he]
  rw [normalized,map_smul,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_le_iff₀ (norm_pos_iff.mpr hz)]
  exact h

#print axioms coefficient_bound
#print axioms plane
end ADM.Slice.Branch.Tensor
