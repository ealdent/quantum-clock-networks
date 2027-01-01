import SliceKickWave
import TorusClipShape

/-! # A cubic error bound for the actual smooth saturation under Gaussian averaging -/
noncomputable section
namespace ADM.Slice.Kick
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open Quantum.Sharp
open ADM.Gowdy.Weyl (phase phase_norm phase_add phase_cont)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open Quantum.TorusAtlas.Clip (single single_cont single_le identity_on)

def symbol (k x : ℝ) := single 1 (k*x)

theorem symbol_cont (k : ℝ) : Continuous (symbol k) :=
  (single_cont 1).comp (continuous_const.mul continuous_id)

theorem symbol_bound (k x : ℝ) : |symbol k x| ≤ 1 := single_le zero_lt_one _

private theorem cubic (y : ℝ) : |single 1 y - y| ≤ 8 * |y| ^ 3 := by
  by_cases h : |y| ≤ 1/2
  · have hh : y^2 ≤ (1:ℝ)^2/4 := by nlinarith [sq_abs y, abs_nonneg y]
    rw [single,identity_on zero_lt_one hh,sub_self,abs_zero]
    positivity
  have hc : |single 1 y| ≤ |y| := Quantum.TorusAtlas.Clip.contract 1 (y^2) y
  have he : 2 ≤ 8 * |y|^2 := by nlinarith
  refine (abs_sub _ _).trans ?_
  linarith only [hc,mul_le_mul_of_nonneg_right he (abs_nonneg y)]

private theorem power_triangle (x t : ℝ) :
    |x + t/2|^3 ≤ 4 * (|x|^3 + |t|^3) := by
  have h : |x+t/2| ≤ |x| + |t| := by
    refine (abs_add_le x _).trans (add_le_add_left ?_ _)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg t]
  apply (pow_le_pow_left₀ (abs_nonneg _) h 3).trans
  linarith only [mul_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg t))
    (sq_nonneg (|x| - |t|))]

private theorem moments (n : ℕ) :
    Integrable (fun x : ℝ => kernel x 0 * x^n) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq (b:=2) (by norm_num)
    (s:=(n:ℝ)) (neg_one_lt_zero.trans_le (Nat.cast_nonneg _))
  apply (hi.const_mul (Real.sqrt (2/π))).congr
  filter_upwards with x
  rw [kernel,Real.rpow_natCast,zero_div,sub_zero]
  ring

private theorem odd_moment : (∫ x : ℝ, kernel x 0 * x) = 0 := by
  have h := integral_neg_eq_self (fun x : ℝ => kernel x 0 * x) volume
  have he (x : ℝ) : kernel (-x) 0 * (-x) = -(kernel x 0 * x) := by
    simp [kernel]
  simp_rw [he] at h
  rw [integral_neg] at h
  linarith

def third := ∫ x : ℝ, kernel x 0 * |x|^3

theorem third_nn : 0 ≤ third :=
  integral_nonneg fun x => mul_nonneg (Peak.positive x 0).le (by positivity)

private theorem third_int : Integrable (fun x : ℝ => kernel x 0 * |x|^3) := by
  refine (moments 3).abs.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [abs_mul,abs_of_pos (Peak.positive _ _),abs_pow]

theorem smear_error {k : ℝ} (hk : 0 ≤ k) (t : ℝ) :
    |smear (symbol k) t - k * (t/2)| ≤ (32*k^3) * (third + |t|^3) := by
  have h₁ : Integrable (fun x : ℝ => kernel x 0 * x) := by
    simpa only [pow_one] using moments 1
  have h₂ := (Peak.integrable 0).mul_const (t/2)
  have h₃ : Integrable (fun x : ℝ => kernel x 0 * (k*(x+t/2))) := by
    refine ((h₁.add h₂).const_mul k).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have he : (∫ x : ℝ, kernel x 0 * (k*(x+t/2))) = k*(t/2) := by
    simp_rw [show ∀ x : ℝ, kernel x 0 * (k*(x+t/2)) =
      k * (kernel x 0 * x + kernel x 0 * (t/2)) from fun x => by ring]
    rw [integral_const_mul,integral_add h₁ h₂,odd_moment,integral_mul_const,
      kernel_integral,one_mul,zero_add]
  have hp := Peak.weighted ((symbol_cont k).comp
    (continuous_id.add (continuous_const (y:=t/2)))) (fun _ => symbol_bound k _) 0
  simp only [Function.comp_apply,id_eq] at hp
  have hq := (Peak.integrable 0).mul_const (|t|^3)
  have hm := (third_int.add hq).const_mul (32*k^3)
  rw [smear_translate,← he,← integral_sub hp h₃,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hm (ae_of_all _ fun x => ?_)).trans_eq ?_
  · simp only [Pi.add_apply,Real.norm_eq_abs,← mul_sub,
      abs_mul,abs_of_pos (Peak.positive x 0)]
    have hb := cubic (k*(x+t/2))
    rw [abs_mul k,abs_of_nonneg hk,mul_pow] at hb
    rw [← mul_assoc] at hb
    have hb' := hb.trans (mul_le_mul_of_nonneg_left (power_triangle x t) (by positivity))
    exact (mul_le_mul_of_nonneg_left hb' (Peak.positive x 0).le).trans_eq (by ring)
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add third_int hq,integral_mul_const,kernel_integral,
      one_mul,third]

#print axioms smear_error
end ADM.Slice.Kick
