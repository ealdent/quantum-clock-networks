import ModularTime.Bounds

/-! From scalar and vector tests of single readings to a linear
inverse estimate for all positive mixtures on a compact window. -/
namespace ModularTime.Stability
open Set Filter Topology Metric MeasureTheory
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {U : ℝ → F} {d : E} {G : F} {C : ℝ}
  {A Q : F →L[ℝ] ℝ} {R : F →L[ℝ] E}

theorem linear [CompleteSpace E] (h : Integrable U ν)
    (m : 0 < A G) (r : R G = 0) (q : Q G = 0) (c : 0 < C)
    (seen : ∀ᵐ x ∂ν, ‖R (U x) - A (U x) • d‖ ≤ C*(‖d‖^2 + Q (U x)))
    (small : ‖d‖ ≤ 1) (localD : C * ‖d‖ ≤ A G/2) :
    ‖d‖ ≤ ((‖R‖+‖A‖+C*‖Q‖+1)/(A G/2))*‖(∫ x, U x ∂ν)-G‖ := by
  let N := ∫ x, U x ∂ν
  let L := R - A.smulRight d
  have le : ‖L N‖ ≤ C * (‖d‖^2 + Q N) := by
    have b : Integrable (fun x => C*(‖d‖^2 + Q (U x))) ν :=
      ((integrable_const _).add (Q.integrable_comp h)).const_mul _
    have j := norm_integral_le_of_norm_le (f := fun x => L (U x)) b seen
    rw [L.integral_comp_comm h,integral_const_mul,
      integral_add (integrable_const _) (Q.integrable_comp h),
      Q.integral_comp_comm h,integral_const] at j
    simpa [N] using j
  have bt : ‖L (N-G)‖ ≤ (‖R‖+‖A‖)*‖N-G‖ := by
    change ‖R (N-G)-A (N-G) • d‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,add_mul]
    exact add_le_add (R.le_opNorm _)
      ((mul_le_of_le_one_right (norm_nonneg _) small).trans (A.le_opNorm _))
  have l : ‖L G‖ = A G * ‖d‖ := by
    simp [L,r,norm_smul,abs_of_pos m]
  have z : A G * ‖d‖ ≤ C * (‖d‖^2 + Q N) + (‖R‖+‖A‖)*‖N-G‖ := by
    rw [← l,show L G=L N-L (N-G) by rw [map_sub,sub_sub_cancel]]
    exact (norm_sub_le _ _).trans (add_le_add le bt)
  have v : Q N ≤ ‖Q‖ * ‖N-G‖ := by
    have e := Q.le_opNorm (N-G)
    rw [map_sub,q,sub_zero,Real.norm_eq_abs] at e
    exact (le_abs_self _).trans e
  change ‖d‖ ≤ _ * ‖N-G‖
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left v c.le,
    mul_le_mul_of_nonneg_right localD (norm_nonneg d),norm_nonneg (N-G)]

theorem separated (h : Integrable U ν) (_m : 0 < A G)
    (seen : ∀ᵐ x ∂ν, A (U x) ≤ A G / 2) :
    A G / 2 ≤ ‖A‖ * ‖(∫ x, U x ∂ν)-G‖ := by
  have z := integral_mono_ae (A.integrable_comp h) (integrable_const (A G/2)) seen
  rw [A.integral_comp_comm h] at z
  simp only [integral_const,measureReal_univ_eq_one,one_smul] at z
  refine le_trans ?_ (A.le_opNorm _)
  rw [map_sub,Real.norm_eq_abs]
  exact le_trans (by linarith) (neg_le_abs _)

end
end ModularTime.Stability
