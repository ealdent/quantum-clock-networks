import ModularTime.LogicalState

/-! Stronger branch of the price curve under the extra determinant condition. -/
namespace ModularTime.Coordination
open Real
noncomputable section
variable {v : ℝ}

def strong (v : ℝ) := log 2 + en (1-2*v)/2 + en v

private theorem test {x : ℝ} (hx : 0 < x) (h : x^2 = 1-2*v) :
    sinh (log x⁻¹) = v/x := by
  rw [sinh_eq, exp_neg, exp_log (inv_pos.mpr hx), inv_inv]
  field_simp
  linarith

theorem State.strong_price (ρ : State v) (hp : ρ.ppt)
    (hv : 0 < v) (high : 1-2*v ≤ v^2) (h : v < 1/2) :
    strong v ≤ ρ.info := by
  let x := √(1-2*v)
  have n : 0 < 1-2*v := by linarith
  have hx : 0 < x := sqrt_pos.mpr n
  have e : x^2 = 1-2*v := sq_sqrt n.le
  have b : x ≤ v := le_of_sq_le_sq (by linarith) hv.le
  have hx1 : x < 1 := by linarith
  have ht : 0 < log x⁻¹ := log_pos (one_lt_inv₀ hx |>.mpr hx1)
  have hu : 0 ≤ log (v/x) := log_nonneg ((one_le_div hx).mpr b)
  have hz : exp (log (v/x)) = sinh (log x⁻¹) := by
    rw [exp_log (div_pos hv hx), test hx e]
  have cost : exp (log (v/x)) ≤ cosh (log x⁻¹) := by
    rw [hz]
    linarith [cosh_sub_sinh (log x⁻¹), exp_pos (-log x⁻¹)]
  obtain ⟨p,q,u,r⟩ := ρ.diagonal hv
  have d := direct ρ.r0 ρ.s0 ρ.unit ρ.gap0 ρ.square ρ.semidefinite p q u r
    ρ.product ρ.total ht hu cost
  have a := mul_le_mul_of_nonneg_right (ρ.outside hp) hu
  rw [hz, cosh_add_sinh, exp_log (inv_pos.mpr hx), log_div (inv_ne_zero hx.ne')
    (by norm_num : (2:ℝ) ≠ 0)] at d
  unfold strong en State.info
  have w : log (1-2*v) = 2*log x := by rw [← e,log_pow]; norm_num
  rw [w]
  rw [log_inv, log_div hv.ne' hx.ne'] at d
  rw [log_div hv.ne' hx.ne'] at a
  linarith only [a,d]

theorem State.full_price (ρ : State (1/2)) (hp : ρ.ppt) :
    ρ.info = strong (1/2) := by
  obtain ⟨hr,ha,hb,hs,hw⟩ := ρ.boundary hp rfl
  unfold info information R A B S rel block strong en
  rw [hr,ha,hb,hs,hw]
  norm_num
  rw [log_div one_ne_zero (by norm_num : (4:ℝ) ≠ 0),show (4:ℝ) = 2^2 by norm_num,log_pow]
  norm_num
  ring

end
end ModularTime.Coordination
