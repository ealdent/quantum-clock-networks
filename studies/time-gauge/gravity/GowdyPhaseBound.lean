import GowdyPhaseRate

/-! # First-order uniform control of the demodulated transfer -/
noncomputable section
namespace ADM.Gowdy.Endpoints
open UV Real Set
open scoped Interval
set_option maxHeartbeats 1100000

variable {k s t m : ℝ}

theorem wave_bound (hk : 1 ≤ k) (hm : 0 < m) (hs : m ≤ s) (ht : m ≤ t) :
    ‖wave k s t‖ ≤ sizeBound m := by
  have hp := zero_lt_one.trans_le hk
  have he : excess k m ≤ excess 1 m :=
    (excess_le hk hm).trans (div_le_self (excess_nonneg _ _) hk)
  have hq := (abs_le.mp (Signal.fluctuation hp hm hs ht)).2
  rw [wave,norm_mul,rotor_norm,one_mul]
  change (scaled k s t).position - 1 ≤ excess k m at hq
  rw [← q_norm] at hq
  unfold sizeBound
  nlinarith [excess_nonneg 1 m]

theorem beta_estimate (hk : 0 < k) (hm : 0 < m) (hs : m ≤ s) (ht : m ≤ t) :
    ‖wave k s t - slow k s t‖ ≤ 1/(8*k^2*m^2) := by
  rw [wave_error]
  refine (beta_uniform hk hm hs ht).trans_eq ?_
  unfold excess; ring

theorem slow_bound (hk : 1 ≤ k) (hm : 0 < m) (hs : m ≤ s) (ht : m ≤ t) :
    ‖slow k s t - 1‖ ≤ sizeBound m / (8*k*m^2) * |t-s| := by
  have hp := zero_lt_one.trans_le hk
  have hd (u : ℝ) (hu : u ∈ Ici m) := slow_deriv hp s (hm.trans_le hu)
  have hb (u : ℝ) (hu : u ∈ Ici m) :
      ‖deriv (slow k s) u‖ ≤ sizeBound m / (8*k*m^2) := by
    have hu' := hm.trans_le hu
    rw [(hd u hu).deriv,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,
      show (8:ℂ)*k*(u:ℂ)^2 = ((8*k*u^2:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 8*k*u^2)]
    exact div_le_div₀ (size_pos m).le (wave_bound hk hm hs hu) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hu 2) (by positivity))
  simpa only [Real.norm_eq_abs,start hp (hm.trans_le hs)] using
    (convex_Ici m).norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (hd u hu).differentiableAt) hb (x := s) hs (y := t) ht

def firstCost (m s t : ℝ) := (1+sizeBound m * |t-s|)/(8*m^2)

theorem first_nonneg (m s t : ℝ) : 0 ≤ firstCost m s t := by
  have := size_pos m; unfold firstCost; positivity

theorem first_bound (hk : 1 ≤ k) (hm : 0 < m) (hs : m ≤ s) (ht : m ≤ t) :
    ‖wave k s t - 1‖ ≤ firstCost m s t / k := by
  have hp := zero_lt_one.trans_le hk
  refine (norm_sub_le_norm_sub_add_norm_sub _ (slow k s t) _).trans ?_
  refine (add_le_add (beta_estimate hp hm hs ht) (slow_bound hk hm hs ht)).trans ?_
  unfold firstCost
  field_simp
  linarith

#print axioms wave_bound
#print axioms beta_estimate
#print axioms slow_bound
#print axioms first_bound
end ADM.Gowdy.Endpoints
