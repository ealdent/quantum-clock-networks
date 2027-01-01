import GowdyVolumeAccelWitness
import GowdyVolumeRotorSlope

/-! # A lower bound for acceleration from the two generator fluctuations

The explicitly time-dependent part can only increase the velocity.
The negative contribution is constrained by the commutator inequality.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAccel
open History VolumeProp VolumeGraph VolumeRotor VolumeFlow Filter Real MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {A : Model E}

theorem weight_nonneg (S : Expansion A) (u : E) : 0 ≤ mean S.weight u := by
  have h := ((Real.tendsto_exp_atBot.pow 2).mul
    (tendsto_const_nhds (x := mean S.base u))).add
      (tendsto_const_nhds (x := mean S.weight u))
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add] at h
  refine ge_of_tendsto' h fun b => ?_
  have hp : 0 ≤ mean (A.C (-b)) u := A.C_pos _ _
  rw [S.split,mean_add,mean_scale] at hp
  have he := mul_nonneg (sq_nonneg (Real.exp b)) hp
  rw [mul_add,← mul_assoc,← mul_pow,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,one_pow,one_mul] at he
  exact he

theorem explicit_nonneg (S : Expansion A) (a : ℝ) (u : E) :
    0 ≤ mean (deriv A.C a) u := by
  rw [(S.derivative a).deriv,mean_scale]
  exact mul_nonneg (by positivity) (weight_nonneg S u)

omit [CompleteSpace E] in
theorem centered_inner {u : E} (hu : u ≠ 0) (y z : E) :
    ⟪reject u y,reject u z⟫_ℂ = ⟪y,z⟫_ℂ - (⟪u,z⟫_ℂ/⟪u,u⟫_ℂ) * ⟪y,u⟫_ℂ := by
  conv_lhs => lhs; unfold reject
  rw [inner_sub_left,inner_smul_left,reject_right hu,mul_zero,sub_zero,
    reject,inner_sub_right,inner_smul_right]

theorem commutator_variance {P C : E →L[ℂ] E}
    (hP : IsSelfAdjoint P) (hC : IsSelfAdjoint C) (u : E) :
    |mean (bracket P C) u| ≤ 2 * ‖reject u (P u)‖ * ‖reject u (C u)‖ := by
  by_cases hu : u = 0
  · simp [hu,mean,reject]
  have he : ⟪u,bracket P C u⟫_ℂ = Complex.I *
      (⟪reject u (P u),reject u (C u)⟫_ℂ - ⟪reject u (C u),reject u (P u)⟫_ℂ) := by
    have hp (x : E) : ⟪P u,x⟫_ℂ = ⟪u,P x⟫_ℂ := hP.isSymmetric u x
    have hc (x : E) : ⟪C u,x⟫_ℂ = ⟪u,C x⟫_ℂ := hC.isSymmetric u x
    rw [bracket_apply,inner_smul_right,inner_sub_right,← hp (C u),
      ← hc (P u),centered_inner hu,centered_inner hu,hp u,hc u]
    ring
  unfold mean
  rw [he]
  refine Complex.abs_re_le_norm _ |>.trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  exact (norm_sub_le _ _).trans
    ((add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans_eq (by ring))

theorem acceleration_loss (S : Expansion A) (a : ℝ) (u : E) :
    -mean (numerator A a) u ≤ 2 * ‖reject u (A.P a u)‖ * ‖reject u (A.C a u)‖ := by
  rw [numerator,mean_add]
  refine le_trans ?_ (commutator_variance (A.P_sa a) (A.C_sa a) u)
  exact (neg_le_neg (le_add_of_nonneg_left (explicit_nonneg S a u))).trans (neg_le_abs _)


#print axioms weight_nonneg
#print axioms explicit_nonneg
#print axioms centered_inner
#print axioms commutator_variance
#print axioms acceleration_loss
end ADM.Gowdy.VolumeAccel
