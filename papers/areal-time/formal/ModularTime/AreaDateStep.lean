import ModularTime.AreaMarkCharge
import ModularTime.AreaDateDifference

/-! Pointwise phase change along an equally spaced list, before integration on
any conditional law. The last sample is zero to include the boundary cost. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {v : ℕ → E} {b r : ℝ}

def phased (t : ℝ) (v : ℕ → E) (i : ℕ) := rotate t ^ i • v i

theorem step_norm (t : ℝ) (v : ℕ → E) (i : ℕ) :
    ‖phased t v (i+1)-phased t v i‖ ≤ ‖v (i+1)-v i‖ + |t| * ‖v (i+1)‖ := by
  have he : phased t v (i+1)-phased t v i =
      (rotate t)^i • (v (i+1)-v i + (rotate t-1) • v (i+1)) := by
    rw [phased,phased,pow_succ,mul_smul,sub_smul,one_smul,smul_add,smul_sub,smul_sub]
    abel
  rw [he,norm_smul,norm_pow,rotate_norm,one_pow,one_mul]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_smul,norm_sub_rev (rotate t)]
  exact mul_le_mul_of_nonneg_right (Marks.rotate_difference t) (norm_nonneg _)

theorem step_quad (hb : 0 ≤ b) (hr : 0 ≤ r) (t : ℝ) (v : ℕ → E) (i : ℕ) :
    b*r*‖phased t v (i+1)-phased t v i‖^2 ≤
      (b+r)*(r*‖v (i+1)-v i‖^2+b*t^2*‖v (i+1)‖^2) := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (step_norm t v i) 2) (mul_nonneg hb hr)
  refine hh.trans ?_
  have ht := sq_nonneg (r*‖v (i+1)-v i‖-b*|t| * ‖v (i+1)‖)
  rw [add_sq,mul_pow |t|,sq_abs]
  rw [sub_sq,mul_pow (b*|t|),mul_pow b,sq_abs] at ht
  linarith only [ht]

theorem step_sum (hb : 0 ≤ b) (hr : 0 ≤ r) (t : ℝ) (hf : v (n+1) = 0) :
    b*r*difference n (phased t v) ≤ (b+r)*(r*difference n v + b*t^2*mass n v) := by
  have h := sum_le_sum (s:=range (n+1)) (fun i _ => step_quad hb hr t v i)
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,
    sum_range_succ (fun i => ‖v (i+1)‖^2),hf,norm_zero,zero_pow (by decide : (2:ℕ)≠0),
    add_zero] at h
  exact h

end ModularTime.Gowdy.HistoryReader.Date
