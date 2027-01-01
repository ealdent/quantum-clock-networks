import SliceBranchBornEstimate

/-! # Uniform operator estimates on a two-packet subspace -/
noncomputable section
namespace ADM.Slice.Branch.Vote
open Pair
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 950000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F P : Op E} {x y : E} {ε : ℝ}

/-- The two Born tests suffice to bound the action, without an instrument assumption. -/
theorem action [CompleteSpace E] (hF : IsSelfAdjoint F)
    (hb : ∀ v, 0 ≤ born F v ∧ born F v ≤ ‖v‖^2) (hx : ‖x‖ = 1)
    (he : 0 < ε) (hl : 1 - ε^2 < born F x) (hr : born F y < ε^2) :
    ‖F x - x‖ < ε ∧ ‖F y‖ < ε ∧ ∀ v, ‖F v‖ ≤ ‖v‖ := by
  have hc : ∀ v, 0 ≤ born (1-F) v ∧ born (1-F) v ≤ ‖v‖^2 := by
    intro v
    rw [born_compl]
    exact ⟨sub_nonneg.mpr (hb v).2,sub_le_self _ (hb v).1⟩
  refine ⟨?_, (sq_lt_sq₀ (norm_nonneg _) he.le).mp ((square_le hF hb y).trans_lt hr),
    fun v => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((square_le hF hb v).trans (hb v).2)⟩
  rw [norm_sub_rev]
  change ‖(1-F) x‖ < ε
  apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
  have ha : IsSelfAdjoint (1 : Op E) := star_one _
  refine (square_le (ha.sub hF) hc x).trans_lt ?_
  rw [born_compl,hx,one_pow]
  linarith only [hl]

private theorem linear_bound (B : Op E) {d : ℝ} (hx : ‖B x‖ ≤ d) (hy : ‖B y‖ ≤ d)
    (α β : ℂ) : ‖B (α • x + β • y)‖ ≤ d * (‖α‖ + ‖β‖) := by
  rw [map_add,map_smul,map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,mul_add,mul_comm d,mul_comm d]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

/-- Control conditioning directly from the separating effect. No independent
lower bound on the norm of an unnormalized superposition is needed. -/
private theorem coeff (hc : ∀ v, ‖F v‖ ≤ ‖v‖) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : ε ≤ 1/4) (hl : ‖F x - x‖ ≤ ε) (hr : ‖F y‖ ≤ ε)
    (α β : ℂ) (hz : ‖α • x + β • y‖ ≤ 1) : ‖α‖ + ‖β‖ ≤ 6 := by
  let z := α • x + β • y
  have h₁ : ‖F z - α • x‖ ≤ ε * (‖α‖ + ‖β‖) := by
    dsimp only [z]
    rw [map_add,map_smul,map_smul,add_sub_right_comm,← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,mul_add,mul_comm ε,mul_comm ε]
    exact add_le_add (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have h₂ : ‖α‖ ≤ ε * (‖α‖ + ‖β‖) + 1 := by
    have h := norm_le_norm_sub_add (α • x) (F z)
    rw [norm_smul,hx,mul_one,norm_sub_rev] at h
    exact h.trans (add_le_add h₁ ((hc z).trans hz))
  have h₃ : ‖β‖ ≤ 1 + ‖α‖ := by
    have h := norm_sub_le (α • x + β • y) (α • x)
    rw [add_sub_cancel_left,norm_smul,hy,mul_one,norm_smul,hx,mul_one] at h
    exact h.trans (add_le_add_right hz _)
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right he (show 0 ≤ ‖α‖+‖β‖ by positivity)]

/-- Both discrepancies are small on the entire unit ball in the packet plane. -/
theorem plane_bound (hc : ∀ v, ‖F v‖ ≤ ‖v‖) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : ε ≤ 1/4) (hl : ‖F x - x‖ ≤ ε) (hr : ‖F y‖ ≤ ε)
    (hp : ‖P x - x‖ ≤ ε) (hq : ‖P y‖ ≤ ε)
    (α β : ℂ) (hz : ‖α • x + β • y‖ ≤ 1) :
    let z := α • x + β • y
    ‖F z - P z‖ ≤ 12*ε ∧ ‖F z - (F^2) z‖ ≤ 12*ε := by
  have hs := coeff hc hx hy he hl hr α β hz
  have h0 : 0 ≤ ε := (norm_nonneg _).trans hr
  have aux (B : Op E) (h₁ : ‖B x‖ ≤ 2*ε) (h₂ : ‖B y‖ ≤ 2*ε) :
      ‖B (α • x + β • y)‖ ≤ 12*ε :=
    (linear_bound B h₁ h₂ α β).trans ((mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 2*ε by positivity)).trans_eq (by ring))
  constructor
  · apply aux (F-P)
    · rw [ContinuousLinearMap.sub_apply,← sub_sub_sub_cancel_right (F x) (P x) x]
      exact (norm_sub_le _ _).trans ((add_le_add hl hp).trans_eq (two_mul ε).symm)
    · exact (norm_sub_le _ _).trans ((add_le_add hr hq).trans_eq (two_mul ε).symm)
  · refine aux (F-F^2) ?_ ?_
    · rw [ContinuousLinearMap.sub_apply,pow_two,ContinuousLinearMap.mul_apply,← map_sub]
      exact (hc _).trans (by rw [norm_sub_rev]; exact hl.trans (by linarith only [h0]))
    · rw [ContinuousLinearMap.sub_apply,pow_two,ContinuousLinearMap.mul_apply]
      exact (norm_sub_le _ _).trans ((add_le_add hr ((hc _).trans hr)).trans_eq (two_mul ε).symm)

theorem coherent_bound (hc : ∀ v, ‖F v‖ ≤ ‖v‖) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : ε ≤ 1/4) (hl : ‖F x - x‖ ≤ ε) (hr : ‖F y‖ ≤ ε)
    (hp : ‖P x - x‖ ≤ ε) (hq : ‖P y‖ ≤ ε) (α β : ℂ) :
    let z := normalized (α • x + β • y)
    ‖F z - P z‖ ≤ 12*ε ∧ ‖F z - (F^2) z‖ ≤ 12*ε := by
  let u := α • x + β • y
  have hz : ‖normalized u‖ ≤ 1 := by
    by_cases h : u = 0
    · simp [h,normalized]
    exact (normalized_unit h).le
  dsimp only
  change ‖F (normalized u) - P (normalized u)‖ ≤ _ ∧
    ‖F (normalized u) - (F^2) (normalized u)‖ ≤ _
  have hu : normalized u = ((‖u‖:ℂ)⁻¹ * α) • x + ((‖u‖:ℂ)⁻¹ * β) • y := by
    unfold normalized
    conv => lhs; arg 2; unfold u
    rw [smul_add,smul_smul,smul_smul]
  rw [hu] at hz ⊢
  exact plane_bound hc hx hy he hl hr hp hq _ _ hz

#print axioms action
#print axioms coherent_bound
end ADM.Slice.Branch.Vote
