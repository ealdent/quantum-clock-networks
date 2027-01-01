import GowdyVolumeUVBase

/-! # Exact occupation coefficients of a single opposite-frequency pair

The lower step at occupation zero has coefficient zero. No nonzero
frequency hypothesis or truncation of the ladder is required. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

variable {w a : ℝ}
namespace Pair
variable (p : Pair w a)

theorem vac_deriv (b : ℝ) :
    HasDerivAt p.vac (-(p.vac b * p.ratio b)/2) b := by
  have h := (hasDerivAt_const b (1 : ℂ)).div (p.du b) (p.un b)
  simp only [Pi.div_def,one_div] at h
  refine h.congr_deriv ?_
  have hne := p.un b
  rw [vac,ratio]
  field_simp
  ring

theorem ratio_deriv (b : ℝ) :
    HasDerivAt p.ratio ((1 - p.ratio b ^ 2)/2 -
      Complex.I * (w:ℂ) * (Real.exp b:ℂ) * p.ratio b) b := by
  refine ((p.dv b).div (p.du b) (p.un b)).congr_deriv ?_
  have hne := p.un b
  rw [ratio]
  field_simp
  ring

theorem amp_zero (b : ℝ) : p.amp b 0 = p.vac b := by rw [amp,pow_zero,mul_one]

theorem amp_init (j : ℕ) : p.amp a j = if j = 0 then 1 else 0 := by
  cases j <;> simp [amp,vac,ratio,p.u_init,p.v_init]

/-- Component form of the infinite tridiagonal evolution equation. -/
theorem amp_deriv (b : ℝ) (j : ℕ) :
    HasDerivAt (fun t => p.amp t j)
      ((j:ℂ)/2 * p.amp b (j-1) - ((j:ℂ)+1)/2 * p.amp b (j+1) -
        Complex.I * (j:ℂ) * (w:ℂ) * (Real.exp b:ℂ) * p.amp b j) b := by
  refine ((p.vac_deriv b).mul ((p.ratio_deriv b).pow j)).congr_deriv ?_
  cases j with
  | zero => simp [amp]; ring
  | succ j =>
    simp only [amp,Nat.cast_succ,Pi.pow_apply,Nat.add_sub_cancel,pow_succ]
    ring

theorem vac_sq (b : ℝ) : ‖p.vac b‖^2 = 1 - ‖p.ratio b‖^2 := by
  have hne := norm_ne_zero_iff.mpr (p.un b)
  rw [vac,ratio,norm_inv,norm_div,inv_pow,div_pow]
  field_simp
  nlinarith only [p.det b]

theorem amp_sq (b : ℝ) (j : ℕ) :
    ‖p.amp b j‖^2 = ‖p.vac b‖^2 * (‖p.ratio b‖^2)^j := by
  rw [amp,norm_mul,norm_pow,mul_pow,pow_right_comm]

theorem amp_hasSum (b : ℝ) : HasSum (fun j => ‖p.amp b j‖^2) 1 := by
  have hr : ‖p.ratio b‖^2 < 1 :=
    pow_lt_one₀ (norm_nonneg _) (p.ratio_lt b) (by decide)
  have h := (hasSum_geometric_of_lt_one (sq_nonneg ‖p.ratio b‖) hr).mul_left (‖p.vac b‖^2)
  rw [show ‖p.vac b‖^2 * (1 - ‖p.ratio b‖^2)⁻¹ = 1 by
    rw [p.vac_sq,mul_inv_cancel₀ (sub_pos.mpr hr).ne']] at h
  exact h.congr_fun (p.amp_sq b)

theorem amp_norm_sq (b : ℝ) : ∑' j, ‖p.amp b j‖^2 = 1 := (p.amp_hasSum b).tsum_eq

/-- Every fixed polynomial moment of the occupation distribution exists. -/
theorem amp_moment (b : ℝ) (m : ℕ) :
    Summable (fun j : ℕ => (j:ℝ)^m * ‖p.amp b j‖^2) := by
  have hr : ‖‖p.ratio b‖^2‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_lt_one₀ (norm_nonneg _) (p.ratio_lt b) (by decide)
  refine ((summable_pow_mul_geometric_of_norm_lt_one m hr).mul_left (‖p.vac b‖^2)).congr ?_
  intro j
  rw [p.amp_sq]
  ring

end Pair

#print axioms Pair.vac_deriv
#print axioms Pair.ratio_deriv
#print axioms Pair.amp_zero
#print axioms Pair.amp_init
#print axioms Pair.amp_deriv
#print axioms Pair.vac_sq
#print axioms Pair.amp_sq
#print axioms Pair.amp_hasSum
#print axioms Pair.amp_norm_sq
#print axioms Pair.amp_moment

end ADM.Gowdy.VolumeUV
