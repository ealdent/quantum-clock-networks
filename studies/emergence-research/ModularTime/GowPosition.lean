import ModularTime.GowWeighted

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
theorem Moments.position_cost (m : Moments h) (p : 0 < t)
    (u : m.excess t ≤ 1) : (m.P t-reference h t)^2 ≤ 3*m.excess t := by
  have a := m.pos t p
  have b := m.heis t p
  have g : 0 < m.Q t := pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) b) a.le
  have r := rate_pos h t
  have n := m.nonnegative p
  have right : rate h t*m.P t ≤ 3 := by
    unfold excess load at u
    linarith [div_pos g r]
  have le : 1 ≤ m.P t*m.Q t := by nlinarith
  have g1 : (rate h t*m.P t-1)^2 ≤ rate h t*m.P t*m.excess t := by
    unfold excess load
    have i : rate h t*m.P t*(m.Q t/rate h t)=m.P t*m.Q t := by field_simp
    nlinarith only [le,i]
  have i : rate h t*(m.P t-reference h t)=rate h t*m.P t-1 := by
    rw [reference,mul_sub,mul_inv_cancel₀ r.ne']
  rw [← i,mul_pow] at g1
  exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (rate_one _ _))).trans
    (g1.trans (mul_le_mul_of_nonneg_right right n))

theorem Waves.measured {w : Waves} (p : 0 < t) (i : w.regular t) :
    close (w.powers t) (base t) := by
  unfold regular at i
  unfold close
  apply i.dominate 3
  filter_upwards [i.small.eventually (gt_mem_nhds zero_lt_one)] with n m
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (w n).position_cost p (le_of_lt m)

theorem rate_limit (t : ℝ) : Tendsto (fun n => rate (tick n) t) atTop (𝓝 1) := by
  have i := ((((small_tick.div_const t).pow 2).div_const 4).const_add 1).sqrt
  simpa [rate,q] using i

theorem base_limit (t : ℝ) : Tendsto (base t) atTop (𝓝 1) := by
  simpa [base,reference] using (rate_limit t).inv₀ one_ne_zero

theorem base_diff (h : ℝ) (p : 0 < s) (r : 0 < t) :
    reference h s - reference h t =
      h^2 * (((t⁻¹)^2-(s⁻¹)^2)/(4*(rate h t+rate h s)*rate h s*rate h t)) := by
  have i := rate_pos h s
  have j := rate_pos h t
  have a : (rate h t-rate h s)*(rate h t+rate h s)=h^2*((t⁻¹)^2-(s⁻¹)^2)/4 := by
    rw [mul_comm,← sq_sub_sq,rate_sq,rate_sq,q,q]
    field_simp
    ring
  unfold reference
  rw [inv_sub_inv i.ne' j.ne']
  rw [show h^2 * (((t⁻¹)^2-(s⁻¹)^2)/(4*(rate h t+rate h s)*rate h s*rate h t)) =
      h^2*((t⁻¹)^2-(s⁻¹)^2)/4/((rate h t+rate h s)*(rate h s*rate h t)) by field_simp,← a]
  field_simp

def contrast (s t : ℝ) := ((t⁻¹)^2-(s⁻¹)^2)/8

theorem base_scaled (p : 0 < s) (r : 0 < t) :
    Tendsto (fun n => (base s n-base t n)/(tick n)^2) atTop (𝓝 (contrast s t)) := by
  have k := rate_limit t
  have l := rate_limit s
  have u := (tendsto_const_nhds (x := ((t⁻¹)^2-(s⁻¹)^2))).div
    ((((k.add l).const_mul 4).mul l).mul k) (by norm_num)
  rw [show 4*((1:ℝ)+1)*1*1=8 by norm_num] at u
  refine u.congr (fun n => ?_)
  rw [base,base,base_diff _ p r,mul_div_cancel_left₀ _ (pow_ne_zero _ (tick_pos _).ne')]
  rfl
end ModularTime.Gowdy

