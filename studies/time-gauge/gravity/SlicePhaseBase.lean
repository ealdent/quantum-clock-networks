import SliceGroup

/-! # A sharp commutator estimate for the phase of a bounded reading -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {Y W B : Op E}

omit [CompleteSpace E] in
theorem kick_phase (Y : Op E) (a : ℝ) :
    kick a Y = NormedSpace.exp ℝ (a • (Complex.I • Y)) := by
  rw [kick, ← Complex.coe_smul, smul_smul, mul_comm]

omit [CompleteSpace E] in
theorem kick_zero (Y : Op E) : kick 0 Y = 1 := by
  rw [kick_phase, zero_smul, NormedSpace.exp_zero]

theorem kick_add (Y : Op E) (a b : ℝ) : kick (a+b) Y = kick a Y * kick b Y := by
  rw [kick_phase, kick_phase, kick_phase, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)

theorem pulse_kick (hy : IsSelfAdjoint Y) (a : ℝ) : Pulse (kick a Y) (kick (-a) Y) where
  left := by rw [← kick_add, neg_add_cancel, kick_zero]
  right := by rw [← kick_add, add_neg_cancel, kick_zero]
  inner := kick_inner a hy

theorem phase_deriv (Y : Op E) (a : ℝ) :
    HasDerivAt (fun r => kick r Y) (kick a Y * (Complex.I • Y)) a := by
  simp_rw [kick_phase]
  exact hasDerivAt_exp_smul_const _ _

theorem commute_of_kicks (h : ∀ a : ℝ, Commute (kick a Y) W) : Commute Y W := by
  have h₁ := (phase_deriv Y 0).mul_const W
  have h₂ := (phase_deriv Y 0).const_mul W
  have he : (fun r => kick r Y * W) = fun r => W * kick r Y := funext fun r => (h r).eq
  rw [he] at h₁
  have h₃ := h₁.unique h₂
  rw [kick_zero, one_mul, smul_mul_assoc, mul_smul_comm] at h₃
  exact smul_right_injective (Op E) Complex.I_ne_zero h₃

theorem kick_bound (hy : IsSelfAdjoint Y) (a : ℝ) : ‖kick a Y‖ ≤ 1 := by
  apply (kick a Y).opNorm_le_bound zero_le_one
  intro x
  rw [kick_norm a hy, one_mul]

/-- Vary the insertion point of W along a pulse whose total strength is a. -/
theorem phase_insert_deriv (Y W : Op E) (a s : ℝ) :
    HasDerivAt (fun r => kick r Y * W * kick (a-r) Y)
      (Complex.I • (kick s Y * (Y*W - W*Y) * kick (a-s) Y)) s := by
  have hd : HasDerivAt (fun r => kick (a-r) Y)
      (-((Complex.I • Y) * kick (a-s) Y)) s := by
    simp_rw [kick_phase]
    simpa only [Function.comp_def, neg_smul, one_smul] using
      ((hasDerivAt_exp_smul_const' (Complex.I • Y) (a-s)).scomp
        (h := fun r => a-r) s ((hasDerivAt_id' s).const_sub a))
  apply (((phase_deriv Y s).mul_const W).fun_mul hd).congr_deriv
  simp only [mul_smul_comm, smul_mul_assoc, mul_neg, mul_sub, sub_mul, smul_sub,
    mul_assoc]
  simp only [sub_eq_add_neg]

theorem kick_commutator_bound (hy : IsSelfAdjoint Y) (a : ℝ) (W : Op E) :
    ‖kick a Y * W - W * kick a Y‖ ≤ |a| * ‖Y*W - W*Y‖ := by
  have hd (s : ℝ) :
      ‖Complex.I • (kick s Y * (Y*W-W*Y) * kick (a-s) Y)‖ ≤ ‖Y*W-W*Y‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    calc
      _ ≤ ‖kick s Y * (Y*W-W*Y)‖ * ‖kick (a-s) Y‖ := norm_mul_le _ _
      _ ≤ ‖kick s Y * (Y*W-W*Y)‖ * 1 :=
        mul_le_mul_of_nonneg_left (kick_bound hy _) (norm_nonneg _)
      _ ≤ ‖Y*W-W*Y‖ := by
        rw [mul_one]
        exact (norm_mul_le _ _).trans
          ((mul_le_mul_of_nonneg_right (kick_bound hy _) (norm_nonneg _)).trans_eq (one_mul _))
  have he := (convex_uIcc (0:ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => kick r Y * W * kick (a-r) Y)
    (f' := fun r => Complex.I • (kick r Y * (Y*W-W*Y) * kick (a-r) Y))
    (C := ‖Y*W-W*Y‖)
    (fun s _ => (phase_insert_deriv Y W a s).hasDerivWithinAt)
    (fun s _ => hd s) left_mem_uIcc right_mem_uIcc
  rw [mul_comm |a|]
  simpa only [sub_self, kick_zero, mul_one, one_mul, sub_zero, Real.norm_eq_abs] using he

#print axioms pulse_kick
#print axioms commute_of_kicks
#print axioms kick_commutator_bound

end ADM.Slice.GroupLaw
