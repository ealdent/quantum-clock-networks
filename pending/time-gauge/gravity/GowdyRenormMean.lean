import GowdyRenormRows

/-!
# Uniform control of the vacuum coefficient

Subtract the flat oscillator term k/2 and the local area term
1/(16 k t²). The remaining terms gain two inverse powers of k, with a
common constant for all reference and observation areas at least r > 0.
-/

noncomputable section
namespace ADM.Gowdy.Renorm
open UV (Step scaled freq)
set_option maxHeartbeats 930000

variable {k s t r : ℝ}

theorem quadratic_mean (hk : 0 < k) (ht : 0 < t) (M : Step) :
    (quadratic k t M).mean - counter k t * M.det =
      k * ‖M.beta‖^2 + (X M * star M.beta).im / (2*t) +
      (X M * star M.beta).re / (8*k*t^2) := by
  rw [Step.beta_sq]
  simp only [Form.mean,quadratic,counter,Step.det,X,Step.beta,Complex.star_def,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  field_simp
  ring

theorem mean_formula (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    let M := scaled k s t
    (raw k s t).mean - counter k t =
      k * ‖M.beta‖^2 + (X M * star M.beta).im / (2*t) +
      (X M * star M.beta).re / (8*k*t^2) := by
  have h := quadratic_mean hk ht (scaled k s t)
  rw [UV.scaled_det hk hs ht,mul_one] at h
  exact h

def meanBound (r : ℝ) := B r ^ 2 + S r * B r / (2*r) + S r * B r / (8*r^2)

private theorem leading_small (hk : 1 ≤ k) (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    k * ‖(scaled k s t).beta‖^2 ≤ B r ^ 2 / k^2 := by
  have hp := zero_lt_one.trans_le hk
  calc
    _ ≤ k * (B r / k^2)^2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (beta_uniform hp hr hs ht) 2) hp.le
    _ = (B r ^ 2 / k^2)/k := by field_simp
    _ ≤ _ := div_le_self (by positivity) hk

theorem mean_uniform (hk : 1 ≤ k) (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    |(raw k s t).mean - counter k t| ≤ meanBound r / k^2 := by
  have hp := zero_lt_one.trans_le hk
  have hu := hr.trans_le ht
  have hb := B_nonneg r
  have hS := S_pos r
  let z := X (scaled k s t) * star (scaled k s t).beta
  have hc : ‖z‖ ≤ S r * B r / k^2 := X_beta_bound hk hr hs ht
  have hi : |z.im/(2*t)| ≤ S r * B r / (2*r) / k^2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*t)]
    calc
      _ ≤ (S r * B r / k^2) / (2*r) :=
        div_le_div₀ (by positivity) ((Complex.abs_im_le_norm z).trans hc) (by positivity) (by gcongr)
      _ = _ := by ring
  have hq : |z.re/(8*k*t^2)| ≤ S r * B r / (8*r^2) / k^2 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 8*k*t^2)]
    have hl : 8*r^2 ≤ 8*k*t^2 := by
      calc
        _ = 8*1*r^2 := by ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ (S r * B r / k^2) / (8*r^2) :=
        div_le_div₀ (by positivity) ((Complex.abs_re_le_norm z).trans hc) (by positivity) hl
      _ = _ := by ring
  rw [mean_formula hp (hr.trans_le hs) hu,meanBound,add_div,add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ hq)
  refine (abs_add_le _ _).trans (add_le_add ?_ hi)
  rw [abs_of_nonneg (by positivity)]
  exact leading_small hk hr hs ht

theorem summable_inv_sq (c : ℝ) : Summable (fun n => c / freq n ^ 2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  refine (((summable_nat_add_iff 1).mpr h).mul_left c).congr fun n => ?_
  push_cast
  unfold freq
  ring

theorem mean_summable (hs : 0 < s) (ht : 0 < t) :
    Summable (fun n => |(raw (freq n) s t).mean - counter (freq n) t|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun n => mean_uniform (UV.freq_ge n) (lt_min hs ht) (min_le_left _ _) (min_le_right _ _))
    (summable_inv_sq _)

#print axioms quadratic_mean
#print axioms mean_formula
#print axioms mean_uniform
#print axioms summable_inv_sq
#print axioms mean_summable
end ADM.Gowdy.Renorm
