import GowdyRenormPrimitive
import GowdyRenormMean

/-! # Uniform square summability of the integrated creation coefficient -/
noncomputable section
namespace ADM.Gowdy.Renorm
open Set MeasureTheory
open UV (freq freq_ge freq_pos scaled)
open scoped Interval
set_option maxHeartbeats 810000

def endpointBound (r : ℝ) := S r / (8*r)

def slowBound (r : ℝ) := B r * S r + S r/(16*r^2)

def pairBound (r L : ℝ) := slowBound r * L + 2*endpointBound r

variable {k s t r a b : ℝ}

theorem endpoint_uniform (hk : 1 ≤ k) (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    ‖endpoint k s t‖ ≤ endpointBound r / k := by
  have hp := zero_lt_one.trans_le hk
  have hu := hr.trans_le ht
  rw [endpoint,norm_div,norm_pow,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos hu]
  norm_num
  calc
    _ ≤ S r / (8*k*r) :=
      div_le_div₀ (S_pos _).le (X_uniform_sq hk hr hs ht) (by positivity) (by gcongr)
    _ = _ := by unfold endpointBound; ring

theorem slow_uniform (hk : 1 ≤ k) (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    ‖slow k s t‖ ≤ slowBound r / k := by
  have hp := zero_lt_one.trans_le hk
  have hu := hr.trans_le ht
  let M := scaled k s t
  have h₁ : ‖(k:ℂ) * M.beta * star M.alpha‖ ≤ B r * S r / k := by
    rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    calc
      _ ≤ k * (B r / k^2) * S r := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (beta_uniform hp hr hs ht) hp.le)
          (alpha_uniform hk hr hs ht) (norm_nonneg _) (by have := B_nonneg r; positivity)
      _ = _ := by field_simp
  have h₂ : ‖X M^2 / (16*k*t^2)‖ ≤ S r / (16*r^2) / k := by
    rw [norm_div,norm_pow,norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos hu]
    norm_num
    calc
      _ ≤ S r / (16*k*r^2) :=
        div_le_div₀ (S_pos _).le (X_uniform_sq hk hr hs ht) (by positivity) (by gcongr)
      _ = _ := by ring
  rw [slowBound,add_div]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

theorem integrated_pair_uniform (hk : 1 ≤ k) (hr : 0 < r)
    (hs : r ≤ s) (ha : r ≤ a) (hb : r ≤ b) :
    ‖(integrated k s a b).pair‖ ≤ pairBound r |b-a| / k := by
  have he : ‖∫ t in a..b, slow k s t‖ ≤ slowBound r / k * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    exact slow_uniform hk hr hs ((le_min ha hb).trans (uIoc_subset_uIcc hu).1)
  rw [integrated_pair_formula (zero_lt_one.trans_le hk) s (hr.trans_le ha) (hr.trans_le hb)]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add he ((norm_sub_le _ _).trans (add_le_add (endpoint_uniform hk hr hs hb)
    (endpoint_uniform hk hr hs ha)))).trans_eq ?_
  unfold pairBound
  ring

theorem integrated_pair_summable (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    Summable (fun n => ‖(integrated (freq n) s a b).pair‖ ^ 2) := by
  let r := min s (min a b)
  have hr : 0 < r := lt_min hs (lt_min ha hb)
  have hrs : r ≤ s := min_le_left _ _
  obtain ⟨hra,hrb⟩ := le_min_iff.mp (show r ≤ min a b from min_le_right _ _)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    (summable_inv_sq (pairBound r |b-a| ^ 2))
  rw [← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (integrated_pair_uniform (freq_ge n) hr hrs hra hrb) 2

#print axioms endpoint_uniform
#print axioms slow_uniform
#print axioms integrated_pair_uniform
#print axioms integrated_pair_summable
end ADM.Gowdy.Renorm
