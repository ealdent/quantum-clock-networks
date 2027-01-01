import GowdyBeamGram

/-! # Cubic cancellation of the residual phase at exact classical balance -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Real (sin cos exp)
open Defect (K K_pos K_gt)

theorem gap_nonneg (x : ℝ) : 0 ≤ gap x := sub_nonneg.mpr (Real.cos_le_one x)
theorem gap_bound (x : ℝ) : gap x ≤ x^2/2 := by
  unfold gap
  linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]

theorem sin_gap (x : ℝ) : sin x ^ 2 ≤ 2*gap x := by
  unfold gap
  nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (1-cos x)]

theorem sin_multiple (m : ℕ) (x : ℝ) : |sin (m*x)| ≤ m*|sin x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add,add_mul,one_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))

theorem gap_half (x : ℝ) : gap x = 2*sin (x/2)^2 := by
  have h := Real.cos_two_mul (x/2)
  rw [mul_div_cancel₀ x two_ne_zero] at h
  unfold gap
  linarith [Real.sin_sq_add_cos_sq (x/2)]

theorem gap_multiple (m : ℕ) (x : ℝ) : gap (m*x) ≤ (m:ℝ)^2*gap x := by
  rw [gap_half,gap_half,mul_div_assoc]
  have h := pow_le_pow_left₀ (abs_nonneg _) (sin_multiple m (x/2)) 2
  rw [mul_pow,sq_abs,sq_abs] at h
  linarith

theorem sin_cancellation (m : ℕ) (x : ℝ) :
    |sin (m*x)-m*sin x| ≤ (m:ℝ)^3 * |sin x| * gap x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    have he : sin (m*x)*cos x+cos (m*x)*sin x - (m+1)*sin x =
        (sin (m*x)-m*sin x) - (sin (m*x)*gap x+sin x*gap (m*x)) := by
      unfold gap
      ring
    rw [he]
    apply (abs_sub _ _).trans
    apply le_trans (b:=(m:ℝ)^3*|sin x| *gap x+(m*|sin x| *gap x + |sin x| *((m:ℝ)^2*gap x)))
    · refine add_le_add ih ((abs_add_le _ _).trans ?_)
      rw [abs_mul,abs_mul,abs_of_nonneg (gap_nonneg x),abs_of_nonneg (gap_nonneg (m*x))]
      exact add_le_add (mul_le_mul_of_nonneg_right (sin_multiple m x) (gap_nonneg x))
        (mul_le_mul_of_nonneg_left (gap_multiple m x) (abs_nonneg _))
    have hg := gap_nonneg x
    rw [show (m:ℝ)^3 * |sin x| * gap x +
        (m*|sin x| *gap x+|sin x| *((m:ℝ)^2*gap x)) =
        ((m:ℝ)^3+m+(m:ℝ)^2)*|sin x| *gap x by ring]
    gcongr
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]

theorem twist_bound (n : ℕ) (r x : ℝ) :
    gap (twist (K n) r x) ≤ r^4*(K n)^4*(gap x)^3 := by
  have hk := K_pos n
  have hg := gap_nonneg x
  have h : |sin (K n*x)/K n - sin x| ≤ K n^2*|sin x| *gap x := by
    rw [div_sub' hk.ne',abs_div,abs_of_pos hk,div_le_iff₀ hk]
    convert sin_cancellation (n+2) x using 1
    unfold K
    ring
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,mul_pow,sq_abs] at he
  apply (gap_bound _).trans
  unfold twist
  rw [mul_pow]
  apply le_trans (b:=(r^2)^2*((K n^2)^2*(2*gap x)*(gap x)^2)/2)
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sin_gap x) (sq_nonneg _)) (sq_nonneg _))) (sq_nonneg _)
  exact le_of_eq (by ring)

#print axioms sin_cancellation
#print axioms twist_bound

end ADM.Gowdy.Beam
