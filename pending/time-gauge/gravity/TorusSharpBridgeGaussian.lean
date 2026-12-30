import TorusSharpBridgeBase

/-! # Uniform calibration error for the Gaussian spectral representation -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace Real
open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {a b k h : ℝ} {i : Fin 5} {A : Detector} {L : Op D} {ha : 0 < a}


private theorem kernel_first (x : ℝ) :
    kernel x 0 * |x| ≤ (Real.sqrt (2/π) * Real.exp (-(1:ℝ)*x^2)) * (1/2) := by
  have h : |x| ≤ Real.exp (x^2) * (1/2) := by
    nlinarith only [Real.add_one_le_exp (x^2),sq_nonneg (|x|-1),sq_abs x]
  refine (mul_le_mul_of_nonneg_left h (Peak.positive x 0).le).trans_eq ?_
  rw [kernel,zero_div,sub_zero,← mul_assoc,mul_assoc (Real.sqrt _),← Real.exp_add]
  ring_nf

private theorem meter_increment (ha : 0 < a) (hk : 0 < k) (x t : ℝ) :
    |meter a k (x+t/2)-meter a k (t/2)| ≤ |x| * k := by
  rw [meter_eq ha,meter_eq ha,saturate,saturate]
  apply clamp_compare.trans
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _),← mul_sub,add_sub_cancel_right,
    abs_mul,abs_of_pos hk,mul_comm]

/-- Smearing the saturated symbol shifts its reading by at most k everywhere,
independently of the scale at which saturation occurs. -/
theorem smear_meter_error (ha : 0 < a) (hk : 0 < k) (t : ℝ) :
    |smear (meter a k) t - meter a k (t/2)| ≤ k := by
  let c := meter a k (t/2)
  have hi := Peak.weighted (f:=fun x => meter a k (x+t/2))
    ((meter_continuous a k).comp (continuous_id.add continuous_const))
    (fun x => meter_bound ha _ _) 0
  have hm := ((((integrable_exp_neg_mul_sq
    (by norm_num : (0:ℝ)<1)).const_mul (Real.sqrt (2/π))).mul_const (1/2:ℝ)).mul_const k)
  have he : (∫ x, kernel x 0 * c) = c := by rw [integral_mul_const,kernel_integral,one_mul]
  change |smear (meter a k) t - c| ≤ k
  rw [smear_translate,← he,← integral_sub hi ((Peak.integrable 0).mul_const c),← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le hm ?_) ?_
  · refine ae_of_all _ fun x => ?_
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (Peak.positive x 0)]
    refine (mul_le_mul_of_nonneg_left (meter_increment ha hk x t) (Peak.positive x 0).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (kernel_first x) hk.le
  · rw [integral_mul_const,integral_mul_const,integral_const_mul,integral_gaussian,
      ← Real.sqrt_mul (by positivity),show 2/π*(π/1)=2 by field_simp]
    apply mul_le_of_le_one_left hk.le
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sq_nonneg (Real.sqrt 2 - 1)]

theorem decoded_smear (ha : 0 < a) (hk : 0 < k) (t : ℝ) :
    |k/2 * (polynomials ha hk (resolution a k)).eval (smear (meter a k) t) -
      smear (meter (a/2) k) t| ≤ 2*k := by
  refine (abs_sub_le _ (meter (a/2) k (t/2)) _).trans ?_
  rw [abs_sub_comm (meter _ _ _),two_mul]
  exact add_le_add (decoded_clamp ha hk t) (smear_meter_error (half_pos ha) hk t)

#print axioms smear_meter_error
#print axioms decoded_smear
end ADM.Quantum.Sharp.Free
