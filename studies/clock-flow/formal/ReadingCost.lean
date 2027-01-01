import ClockFlow.Sender
import Mathlib.Analysis.Real.Pi.Bounds

/-! A quantitative lower bound on the fractional size of a late
high-fidelity quantum reader. Lengths w and R are half-widths. -/
noncomputable section
namespace ClockFlow.Broadcast
open Real Set Wedge
variable {a b c d m r s t R T w : ℝ} {k : ℕ}

variable {x : ℝ}

theorem log_width (p : 0 < w) (u : b ≤ x) (h : 2*w ≤ b) :
    log ((x+w)/(x-w)) ≤ 4*w/b := by
  have f : 0 < x-w := by linarith
  apply (log_le_sub_one_of_pos (div_pos (by linarith : 0 < x+w) f)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ f,add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add,
    le_div_iff₀ (by linarith : 0<b)]
  nlinarith

def fraction (R T w : ℝ) := 4*w/(T-R)

theorem corner_span (p : 0 < w) (h : 2*w ≤ T-R) (u : |x| ≤ R) :
    span (T-x-w) (T+x-w) (T-x+w) (T+x+w) ≤ fraction R T w := by
  obtain ⟨l,r⟩ := abs_le.mp u
  exact max_le (log_width p (by linarith : T-R ≤ T-x) h)
    (log_width p (by linarith : T-R ≤ T+x) h)

theorem relative (p : 0 < w) (h : 2*w ≤ T-R) :
    fraction R T w ∈ Ioc (0:ℝ) 2 := by
  have j : 0 < T-R := by linarith
  exact ⟨div_pos (by linarith) j,(div_le_iff₀ j).mpr (by linarith)⟩

theorem read_price {F d : ℝ} (m0 : 0 ≤ m) (p : 0<w) (h : 2*w ≤ T-R)
    (q : 2 ≤ d) (good : 7/8 ≤ F)
    (f : F ≤ d⁻¹+(1-d⁻¹)/2+√(fine (fraction R T w) m)) :
    T-R ≤ 320*w*m := by
  have i : d⁻¹ ≤ 1/2 := by rw [one_div]; exact inv_anti₀ (by norm_num) q
  have u := relative p h
  have a : 1/8 ≤ √(fine (fraction R T w) m) := by linarith
  have j := (pow_le_pow_left₀ (by norm_num) a 2).trans_eq
    (sq_sqrt (fine_nonneg u.1.le m0))
  have y : 1+fraction R T w/(4*π) ≤ 5/4 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith [u.2,pi_gt_three]
  have v := j.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left y u.1.le) m0)
  rw [fraction,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0<T-R)] at v
  linarith

end ClockFlow.Broadcast
