import SplitLocalPulseTaylor

/-! # Two-sided estimates on the loss of return probability -/
noncomputable section
namespace ADM.Split.LocalPulse
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 900000
set_option maxRecDepth 2600
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Slice.Pair.Op H} {u : H} {b C D t : ℝ}

open SplitWick.Recovery

omit [CompleteSpace H] in
private theorem proj_le (hu : ‖u‖ = 1) (x : H) :
    ‖x - ⟪u,x⟫_ℂ • u‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,hu,mul_one,inner_smul_right,←inner_conj_symm x u,
    Complex.mul_conj]
  change ‖x‖^2 - 2 * Complex.normSq ⟪u,x⟫_ℂ + ‖⟪u,x⟫_ℂ‖^2 ≤ ‖x‖^2
  rw [Complex.normSq_eq_norm_sq]
  linarith [sq_nonneg ‖⟪u,x⟫_ℂ‖]

omit [CompleteSpace H] in
private theorem proj_error (hu : ‖u‖ = 1) (v y : H) (hy : ⟪u,y⟫_ℂ = 0) :
    ‖v - ⟪u,v⟫_ℂ • u - y‖ ≤ ‖v - u - y‖ := by
  have h := proj_le hu (v-u-y)
  rw [inner_sub_right,inner_sub_right,hy,sub_zero,inner_self_eq_norm_sq_to_K,hu,
    RCLike.ofReal_one,one_pow,sub_smul,one_smul] at h
  rwa [show v - u - y - (⟪u,v⟫_ℂ • u - u) = v - ⟪u,v⟫_ℂ • u - y by abel] at h

theorem loss_eq (hA : IsSelfAdjoint A) (hu : ‖u‖ = 1) (t : ℝ) :
    1 - ‖⟪u,evolve A t u⟫_ℂ‖^2 = ‖evolve A t u - ⟪u,evolve A t u⟫_ℂ • u‖^2 :=
  loss_formula hu ((evolve_norm hA t u).trans hu)

theorem loss_upper (hA : IsSelfAdjoint A) (hu : ‖u‖ = 1) (t : ℝ) :
    1 - ‖⟪u,evolve A t u⟫_ℂ‖^2 ≤ t^2 * ‖A u‖^2 := by
  have h := proj_error hu (evolve A t u) 0 (inner_zero_right _)
  rw [sub_zero,sub_zero] at h
  rw [loss_eq hA hu,←sq_abs t,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (displacement hA u t)) 2

theorem loss_lower (hA : IsSelfAdjoint A) (hu : ‖u‖ = 1) (hz : ⟪u,A u⟫_ℂ = 0) (t : ℝ) :
    (max 0 (|t| * ‖A u‖ - t^2 * ‖A (A u)‖ / 2))^2 ≤
      1 - ‖⟪u,evolve A t u⟫_ℂ‖^2 := by
  let y := t • (-Complex.I • A u)
  have hy : ⟪u,y⟫_ℂ = 0 := by
    unfold y
    rw [←Complex.coe_smul,inner_smul_right,inner_smul_right,hz,mul_zero,mul_zero]
  have hn : ‖y‖ = |t| * ‖A u‖ := by
    rw [show y = t • (-Complex.I • A u) from rfl,norm_smul,norm_smul,norm_neg,
      Complex.norm_I,one_mul,Real.norm_eq_abs]
  let p := evolve A t u - ⟪u,evolve A t u⟫_ℂ • u
  have hd : ‖p-y‖ ≤ t^2 * ‖A (A u)‖ / 2 :=
    (proj_error hu _ y hy).trans (remainder hA u t)
  rw [loss_eq hA hu]
  apply pow_le_pow_left₀ (le_max_left _ _)
  refine max_le (norm_nonneg _) ?_
  have h := norm_sub_norm_le y p
  rw [norm_sub_rev y p,hn] at h
  exact sub_le_comm.mp (h.trans hd)

#print axioms loss_eq
#print axioms loss_upper
#print axioms loss_lower
end ADM.Split.LocalPulse
