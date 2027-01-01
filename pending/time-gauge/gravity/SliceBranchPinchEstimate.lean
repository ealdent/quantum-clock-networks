import SliceBranchPinchBase

/-! # Disturbance from a nearly certain initial projection -/
noncomputable section
namespace ADM.Slice.Branch
open Pair Resolve
open scoped InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1350000

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype ι] {P A B : Op E} {x y : E} {α β : ℂ} {ε : ℝ}

theorem projection_born (hP : IsSelfAdjoint P) (hPP : P*P=P) (x : E) :
    born P x = ‖P x‖^2 := by
  have hp : ⟪P x,P x⟫_ℂ = ⟪x,P (P x)⟫_ℂ := hP.isSymmetric _ _
  rw [← ContinuousLinearMap.mul_apply,hPP] at hp
  rw [born,← hp]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem branch_orthogonal (hP : IsSelfAdjoint P) (hPP : P*P=P) (x : E) :
    ⟪P x,(1-P) x⟫_ℂ = 0 := by
  have h : ⟪P x,(1-P) x⟫_ℂ = ⟪x,P ((1-P) x)⟫_ℂ := hP.isSymmetric _ _
  rw [h,← ContinuousLinearMap.mul_apply,mul_sub,mul_one,hPP,sub_self,
    ContinuousLinearMap.zero_apply,inner_zero_right]

theorem projection_contract (hP : IsSelfAdjoint P) (hPP : P*P=P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  have he := born_compl P x
  rw [projection_born (other_self hP) (other_idem hPP),projection_born hP hPP] at he
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (sub_nonneg.mp (he ▸ sq_nonneg _ : 0 ≤ ‖x‖^2 - ‖P x‖^2))

variable (D : Detector ι E)

/-- A binary observable with values ±1 has norm at most one. -/
theorem event_reflection (S : Finset ι) (v : E) :
    ‖v - (D.event S v + D.event S v)‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ),inner_add_right,RCLike.re_to_complex,Complex.add_re,
    ← two_smul ℝ (D.event S v),norm_smul,Real.norm_ofNat]
  linarith only [D.event_sq_le S v]

theorem event_cross_orthogonal (S : Finset ι) (hx : ‖x‖ ≤ 1) (ho : ⟪x,y⟫_ℂ = 0) :
    |2 * (⟪x,D.event S y⟫_ℂ).re| ≤ ‖y‖ := by
  have hi := (Complex.abs_re_le_norm ⟪x,y - (D.event S y + D.event S y)⟫_ℂ).trans
    ((norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hx).trans (event_reflection D S y)))
  rwa [inner_sub_right,inner_add_right,ho,zero_sub,Complex.neg_re,abs_neg,
    Complex.add_re,← two_mul] at hi

variable (U : E ≃ₗᵢ[ℂ] E)

/-- If the branch is almost certain, its disturbance is small for every
subsequent event. Includes the separate error for keeping the branch tag. -/
theorem branch_disturbance (hP : IsSelfAdjoint P) (hPP : P*P=P) (hx : ‖x‖ = 1)
    (S T : Finset ι) :
    let v := U ((1-P) x)
    |born (branchBlock P U (D.event S) + branchBlock (1-P) U (D.event T)) x -
        born (D.event S) (U x)| ≤ ‖(1-P) x‖ + |born (D.event T) v - born (D.event S) v| := by
  let u := U (P x)
  let v := U ((1-P) x)
  have hu : ‖u‖ ≤ 1 := by
    rw [show u = U (P x) from rfl,U.norm_map]
    exact (projection_contract hP hPP x).trans_eq hx
  have ho : ⟪u,v⟫_ℂ = 0 := by
    unfold u v
    rw [U.inner_map_map,branch_orthogonal hP hPP]
  have he : U x = u + v := by
    unfold u v
    rw [← map_add,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,add_sub_cancel]
  have hu' : born (branchBlock P U (D.event S) + branchBlock (1-P) U (D.event T)) x =
      born (D.event S) u + born (D.event T) v := by
    unfold u v
    rw [← block_born hP U (D.event S) x,← block_born (other_self hP) U (D.event T) x]
    rw [born,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
    rfl
  dsimp only
  rw [hu',he,born_add (D.event_self S)]
  have hv : ‖v‖ = ‖(1-P) x‖ := U.norm_map _
  rw [show born (D.event S) u + born (D.event T) v -
        (born (D.event S) u + born (D.event S) v + 2 * (⟪u,D.event S v⟫_ℂ).re) =
        (born (D.event T) v - born (D.event S) v) - 2 * (⟪u,D.event S v⟫_ℂ).re by ring]
  refine (abs_sub _ _).trans ?_
  rw [add_comm]
  exact add_le_add ((event_cross_orthogonal D S hu ho).trans_eq hv) le_rfl

theorem branch_adjust (hP : IsSelfAdjoint P) (hPP : P*P=P) (hx : ‖x‖ = 1)
    (hp : ‖(1-P) x‖ ≤ ε) (S T : Finset ι) :
    |born (branchBlock P U (D.event S) + branchBlock (1-P) U (D.event T)) x -
        born (D.event S) (U x)| ≤ 2*ε := by
  let v := U ((1-P) x)
  have hv : ‖v‖^2 ≤ ε := by
    unfold v
    rw [U.norm_map,sq]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((projection_contract (other_self hP) (other_idem hPP) x).trans_eq hx)).trans hp
  have hs : 0 ≤ born (D.event S) v ∧ born (D.event S) v ≤ ‖v‖^2 := D.event_bounds _ _
  have ht : 0 ≤ born (D.event T) v ∧ born (D.event T) v ≤ ‖v‖^2 := D.event_bounds _ _
  have he : |born (D.event T) v - born (D.event S) v| ≤ ε :=
    abs_le.mpr ⟨by linarith only [hv,hs.2,ht.1],by linarith only [hv,hs.1,ht.2]⟩
  rw [two_mul]
  exact (branch_disturbance D U hP hPP hx S T).trans (add_le_add hp he)

theorem pinch_adjust (hP : IsSelfAdjoint P) (hPP : P*P=P) (hx : ‖x‖ = 1)
    (hp : ‖(1-P) x‖ ≤ ε) (S : Finset ι) :
    |born (pinch P U (D.event S)) x - born (D.event S) (U x)| ≤ ε := by
  have h := branch_disturbance D U hP hPP hx S S
  dsimp only at h
  rw [sub_self,abs_zero,add_zero] at h
  exact h.trans hp

#print axioms event_cross_orthogonal
#print axioms branch_disturbance
#print axioms branch_adjust
#print axioms pinch_adjust
end ADM.Slice.Branch
