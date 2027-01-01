import SliceAccuracyRoundCut

/-! # A common inverse square root near the identity -/
noncomputable section
namespace ADM.Slice.Accuracy.Round
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {V : Op E}
open scoped ContinuousFunctionalCalculus
local instance : CStarAlgebra (Op E) where

/-- The lower truncation only defines the function away from the spectral
interval in which it will be used. -/
private def scale (t : ℝ) := (Real.sqrt (max t (1/2)))⁻¹

private theorem scale_continuous : Continuous scale := by
  apply Continuous.inv₀ (Continuous.sqrt (continuous_id.max continuous_const))
  intro x
  exact (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (le_max_right x (1/2)))).ne'

private theorem scale_spec {t : ℝ} (ht : 1/2 ≤ t) :
    t * scale t * scale t = 1 ∧ |scale t - 1| ≤ |t-1| := by
  have hp : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ht
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  rw [scale,max_eq_left ht]
  constructor
  · rw [mul_assoc,← sq,inv_pow,he,mul_inv_cancel₀ hp.ne']
  have hl : 1/2 ≤ Real.sqrt t := by nlinarith only [ht,he,hs]
  have hm : 1 ≤ Real.sqrt t * (1 + Real.sqrt t) := by nlinarith only [hl,ht,he]
  have hg : (Real.sqrt t)⁻¹ * (Real.sqrt t * (1 + Real.sqrt t)) = 1 + Real.sqrt t :=
    inv_mul_cancel_left₀ hs.ne' _
  have hq : ((Real.sqrt t)⁻¹ - 1) * (Real.sqrt t * (1 + Real.sqrt t)) = 1-t := by
    rw [sub_mul,hg,one_mul]
    nlinarith only [he]
  refine (le_mul_of_one_le_right (abs_nonneg _) hm).trans_eq ?_
  rw [← abs_of_nonneg (zero_le_one.trans hm),← abs_mul,hq,abs_sub_comm]

def normalize (V : Op E) : Op E := cfc scale V

theorem normalize_self (V : Op E) : IsSelfAdjoint (normalize V) := IsSelfAdjoint.cfc

private theorem spectral_error (hV : IsSelfAdjoint V) {x : ℝ} (hx : x ∈ spectrum ℝ V) :
    |x-1| ≤ ‖V-1‖ := by
  have h := norm_apply_le_norm_cfc (fun t : ℝ => t-1) V hx (by fun_prop) hV
  rwa [cfc_sub _ _ V (by fun_prop) (by fun_prop),cfc_id' ℝ V hV,
    cfc_const_one ℝ V hV,Real.norm_eq_abs] at h

private theorem normalize_spec (hV : IsSelfAdjoint V) (h : ‖V-1‖ ≤ 1/2)
    {x : ℝ} (hx : x ∈ spectrum ℝ V) : 1/2 ≤ x := by
  linarith only [(abs_le.mp ((spectral_error hV hx).trans h)).1]

theorem normalize_close (hV : IsSelfAdjoint V) (h : ‖V-1‖ ≤ 1/2) :
    ‖normalize V - 1‖ ≤ ‖V-1‖ := by
  have he : normalize V - 1 = cfc (fun x : ℝ => scale x - 1) V := by
    rw [cfc_sub _ _ V scale_continuous.continuousOn (by fun_prop),cfc_const_one ℝ V hV]
    rfl
  rw [he]
  refine norm_cfc_le (norm_nonneg _) fun x hx => ?_
  rw [Real.norm_eq_abs]
  exact (scale_spec (normalize_spec hV h hx)).2.trans (spectral_error hV hx)

theorem normalize_norm (hV : IsSelfAdjoint V) (h : ‖V-1‖ ≤ 1/2) :
    ‖normalize V‖ ≤ 2 := by
  have h₁ : ‖(1 : Op E)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [ContinuousLinearMap.one_apply,one_mul]
  have hn := norm_sub_norm_le (normalize V) 1
  linarith only [h₁,hn,normalize_close hV h,h]

theorem normalize_inverse (hV : IsSelfAdjoint V) (h : ‖V-1‖ ≤ 1/2) :
    V * normalize V * normalize V = 1 := by
  have hs := scale_continuous
  have he : cfc (fun x : ℝ => x * scale x * scale x) V = 1 := by
    refine Eq.trans ?_ (cfc_const_one ℝ V hV)
    apply cfc_congr
    exact fun _ hx => (scale_spec (normalize_spec hV h hx)).1
  have hi : Continuous (fun x : ℝ => x) := continuous_id
  rw [cfc_mul (fun x : ℝ => x * scale x) scale V (hi.mul hs).continuousOn hs.continuousOn,
    cfc_mul (fun x : ℝ => x) scale V hi.continuousOn hs.continuousOn,cfc_id' ℝ V hV] at he
  exact he

theorem normalize_sandwich (hV : IsSelfAdjoint V) (h : ‖V-1‖ ≤ 1/2) :
    normalize V * V * normalize V = 1 := by
  have he := (cfc_commute_cfc scale (fun x : ℝ => x) V).eq
  rw [cfc_id' ℝ V hV] at he
  rw [normalize,he]
  exact normalize_inverse hV h

/-- A bounded divided difference lets us estimate normalization on each
individual sector from the sum error restricted to that sector. -/
private def slope (t : ℝ) : ℝ :=
  -(Real.sqrt (max t (1/2)) * (1 + Real.sqrt (max t (1/2))))⁻¹

private theorem slope_continuous : Continuous slope := by
  have h : Continuous (fun x : ℝ => Real.sqrt (max x (1/2))) :=
    (continuous_id.max continuous_const).sqrt
  apply Continuous.neg
  apply Continuous.inv₀ (h.mul (continuous_const.add h))
  intro x
  have h₁ := Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (le_max_right x (1/2)))
  exact (mul_pos h₁ (add_pos one_pos h₁)).ne'

private theorem slope_spec {t : ℝ} (ht : 1/2 ≤ t) :
    slope t * (t-1) = scale t - 1 ∧ |slope t| ≤ 1 := by
  have hp : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ht
  have hs := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  have hl : 1/2 ≤ Real.sqrt t := by nlinarith only [ht,he,hs]
  have hm : 1 ≤ Real.sqrt t * (1 + Real.sqrt t) := by nlinarith only [hl,ht,he]
  rw [slope,scale,max_eq_left ht]
  constructor
  · field_simp
    nlinarith only [he]
  · rw [abs_neg,abs_inv,abs_of_pos (zero_lt_one.trans_le hm)]
    exact inv_le_one_of_one_le₀ hm

theorem normalize_partial (hV : IsSelfAdjoint V) (h : ‖V-1‖ ≤ 1/2) (A : Op E) :
    ‖(normalize V - 1) * A‖ ≤ ‖(V-1) * A‖ := by
  have hl : ‖cfc slope V‖ ≤ 1 := by
    refine norm_cfc_le zero_le_one fun x hx => ?_
    rw [Real.norm_eq_abs]
    exact (slope_spec (normalize_spec hV h hx)).2
  have he : cfc (fun x : ℝ => slope x * (x-1)) V =
      cfc (fun x : ℝ => scale x - 1) V := by
    apply cfc_congr
    exact fun _ hx => (slope_spec (normalize_spec hV h hx)).1
  rw [cfc_mul slope (fun x : ℝ => x-1) V slope_continuous.continuousOn (by fun_prop),
    cfc_sub _ _ V (by fun_prop) (by fun_prop),cfc_id' ℝ V hV,
    cfc_sub _ _ V scale_continuous.continuousOn (by fun_prop),cfc_const_one ℝ V hV] at he
  rw [normalize,← he,mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hl)

#print axioms normalize_partial
#print axioms scale_spec
#print axioms normalize_self
#print axioms normalize_close
#print axioms normalize_norm
#print axioms normalize_inverse
#print axioms normalize_sandwich
end ADM.Slice.Accuracy.Round
