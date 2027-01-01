import SliceLinearSharpBase

/-! # Quadratic grouped overlap and linear individual overlap -/
noncomputable section
namespace ADM.Slice.Accuracy.Duplicate
open Pair Cone
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {u ε : ℝ}

theorem contractions (hu : 0 < u) (hs : u ≤ 1/2) (i : Idx) :
    ‖effect u i‖ ≤ 1 :=
  effect_norm (effect_self u) (effect_pos hu hs) (effect_total u) i

theorem total (u : ℝ) : A u + (B u true + B u false) = 1 := by
  simpa only [Fintype.sum_option,Fintype.sum_bool,effect] using effect_total u

theorem square (u : ℝ) : A u * A u = ((1-u^2:ℝ):ℂ) • A u := by
  apply ContinuousLinearMap.ext
  intro x
  simp [A,smul_smul]
  ring_nf

theorem grouped_product (u : ℝ) : A u * (B u true + B u false) = ((u^2:ℝ):ℂ) • A u := by
  rw [show B u true + B u false = 1 - A u from eq_sub_of_add_eq' (total u),
      mul_sub,mul_one,square,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,
      sub_sub_cancel]

theorem grouped_reverse (u : ℝ) : (B u true + B u false) * A u = ((u^2:ℝ):ℂ) • A u := by
  rw [show B u true + B u false = 1 - A u from eq_sub_of_add_eq' (total u),
      sub_mul,one_mul,square,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,
      sub_sub_cancel]

theorem grouped_small (hu : 0 < u) (hs : u ≤ 1/2) :
    ‖A u * (B u true + B u false)‖ ≤ u^2 := by
  rw [grouped_product,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg u)]
  exact mul_le_of_le_one_right (sq_nonneg _) (contractions hu hs none)

theorem individual_value (u : ℝ) :
    (A u * B u true) (e true) = (((1-u^2)*u/2:ℝ):ℂ) • e false := by
  simp [A,B,inner_add_left,e_real]
  ring_nf

theorem individual_large (hu : 0 < u) (hs : u ≤ 1/2) :
    u/4 ≤ ‖A u * B u true‖ := by
  have he := (A u * B u true).le_opNorm (e true)
  rw [individual_value,norm_smul,e_norm,e_norm,mul_one,mul_one,Complex.norm_real,
    Real.norm_eq_abs] at he
  have h : 1/2 ≤ 1-u^2 := by nlinarith
  refine le_trans ?_ ((le_abs_self _).trans he)
  nlinarith [mul_le_mul_of_nonneg_right h hu.le]

/-- Only the repaired singleton needs an operator-norm cap. -/
theorem repair_lower (hu : 0 < u) (hs : u ≤ 1/2)
    {R S : Op H} (hr : ‖R‖ ≤ 1) (hzero : R * S = 0)
    (ha : ‖R - A u‖ ≤ ε) (hb : ‖S - B u true‖ ≤ ε) :
    u/8 ≤ ε := by
  have he : A u * B u true = (A u - R) * B u true + R * (B u true - S) := by
    rw [sub_mul,mul_sub,hzero,sub_zero,sub_add_cancel]
  have ha' : ‖A u - R‖ ≤ ε := by rwa [norm_sub_rev]
  have hb' : ‖B u true - S‖ ≤ ε := by rwa [norm_sub_rev]
  have hl : u/4 ≤ ε + ε := by
    apply (individual_large hu hs).trans
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (show ‖B u true‖ ≤ 1 from contractions hu hs (some true))).trans ha'))
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hr).trans hb')))
  linarith

#print axioms grouped_small
#print axioms individual_large
#print axioms repair_lower

end ADM.Slice.Accuracy.Duplicate
