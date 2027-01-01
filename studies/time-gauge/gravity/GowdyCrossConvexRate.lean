import GowdyCrossConvexBase

/-! # The local and integrated rescaled energy balances

Two complementary nonnegative terms control the derivatives of E and E/t².
The second polarization contributes its time derivative to the former and
its spatial derivative to the latter.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Convex
open Real Canonical Set
set_option maxHeartbeats 950000
set_option maxRecDepth 2800

def remainder (φ ψ : Field) (p : ℝ × ℝ) := dt φ p ^ 2 + weight φ p * dx ψ p ^ 2

variable {φ ψ : Field} {p : ℝ × ℝ} {s t : ℝ}

theorem production_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (production φ ψ) :=
  fun p hp => ((hφ.first_x p hp).pow 2).add
    ((weight_smooth hφ p hp).mul ((hψ.first_t p hp).pow 2))

theorem remainder_smooth (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth1 (remainder φ ψ) :=
  fun p hp => ((hφ.first_t p hp).pow 2).add
    ((weight_smooth hφ p hp).mul ((hψ.first_x p hp).pow 2))

theorem density_split (φ ψ : Field) (p : ℝ × ℝ) :
    density φ ψ p = p.1 / 2 * (production φ ψ p + remainder φ ψ p) := by
  unfold density Gowdy.energy production remainder
  ring

theorem production_nonneg (φ ψ : Field) (hp : 0 < p.1) : 0 ≤ production φ ψ p := by
  have := weight_pos φ hp
  unfold production
  positivity

theorem remainder_nonneg (φ ψ : Field) (hp : 0 < p.1) : 0 ≤ remainder φ ψ p := by
  have := weight_pos φ hp
  unfold remainder
  positivity

theorem density_nonneg (φ ψ : Field) (hp : 0 < p.1) : 0 ≤ density φ ψ p := by
  rw [density_split]
  exact mul_nonneg (half_pos hp).le (add_nonneg (production_nonneg φ ψ hp) (remainder_nonneg φ ψ hp))

theorem E_nonneg (φ ψ : Field) (ht : 0 < t) : 0 ≤ E φ ψ t :=
  mul_nonneg ht.le (intervalIntegral.integral_nonneg (by positivity)
    (fun x _ => density_nonneg φ ψ (p := (t,x)) ht))

theorem growth_nonneg (φ ψ : Field) (ht : 0 < t) : 0 ≤ growth φ ψ t :=
  mul_nonneg ht.le (intervalIntegral.integral_nonneg (by positivity)
    (fun x _ => production_nonneg φ ψ (p := (t,x)) ht))

theorem local_balance (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ) (hp : 0 < p.1) :
    dt (up (density φ ψ)) p = dx (up (current φ ψ)) p + p.1 * production φ ψ p := by
  have h := density_current hφ.regular hψ.regular p hp
  rw [(hw p hp).1,(hw p hp).2] at h
  have ht : dt (up (density φ ψ)) p = 1 * density φ ψ p + p.1 * dt (density φ ψ) p :=
    ((hasDerivAt_id' p.1).mul ((density_smooth hφ hψ).t p hp)).deriv
  have hx : dx (up (current φ ψ)) p = p.1 * dx (current φ ψ) p :=
    (((current_smooth hφ hψ).x p hp).const_mul p.1).deriv
  rw [ht,hx,sub_eq_iff_eq_add.mp h,density_split]
  unfold production remainder
  ring

theorem E_total (φ ψ : Field) : E φ ψ = fun t => total (up (density φ ψ)) t 0 := by
  funext t
  rw [E,total,zero_add]
  simp only [up,intervalIntegral.integral_const_mul]

theorem E_rate (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (ht : 0 < t) :
    HasDerivAt (E φ ψ) (growth φ ψ t) t := by
  rw [E_total]
  refine (ArealReduction.total_rate (density_smooth hφ hψ).upward ht).congr_deriv ?_
  have hc := (current_smooth hφ hψ).upward
  have hx := space_cont hc.dx_cont ht
  have hp := space_cont (production_smooth hφ hψ).cont ht
  have he : up (current φ ψ) (t,2*π) = up (current φ ψ) (t,0) := by
    simpa only [zero_add] using
      (current_periodic hφ.regular hψ.regular hf hh).upward t ht 0
  rw [total,zero_add]
  simp_rw [fun x => local_balance hφ hψ hw (p := (t,x)) ht]
  rw [intervalIntegral.integral_add (hx.intervalIntegrable _ _)
      ((continuous_const.mul hp).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => up (current φ ψ) (t,x))
      (fun x _ => hc.x (t,x) ht) (hx.intervalIntegrable _ _),he,sub_self,zero_add,
    intervalIntegral.integral_const_mul,growth]

theorem growth_split (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (ht : 0 < t) :
    (2/t)*E φ ψ t = growth φ ψ t + t * ∫ x in 0..2*π, remainder φ ψ (t,x) := by
  have hp := space_cont (production_smooth hφ hψ).cont ht
  have hr := space_cont (remainder_smooth hφ hψ).cont ht
  simp only [E,density_split,growth]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hr.intervalIntegrable _ _)]
  field_simp

theorem growth_le (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (ht : 0 < t) :
    growth φ ψ t ≤ (2/t)*E φ ψ t := by
  rw [growth_split hφ hψ ht]
  exact le_add_of_nonneg_right (mul_nonneg ht.le (intervalIntegral.integral_nonneg
    (by positivity) (fun x _ => remainder_nonneg φ ψ (p := (t,x)) ht)))

theorem ratio_rate (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (hw : Waves φ ψ)
    (hf : Periodic φ) (hh : Periodic ψ) (ht : 0 < t) :
    HasDerivAt (fun u => E φ ψ u / u^2)
      (-((∫ x in 0..2*π, remainder φ ψ (t,x)) / t)) t := by
  refine ((E_rate hφ hψ hw hf hh ht).div ((hasDerivAt_id' t).pow 2)
    (sq_pos_of_pos ht).ne').congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,mul_one]
  have h := growth_split hφ hψ ht
  field_simp at h ⊢
  linear_combination -h

#print axioms remainder
#print axioms production_smooth
#print axioms remainder_smooth
#print axioms density_split
#print axioms production_nonneg
#print axioms remainder_nonneg
#print axioms density_nonneg
#print axioms E_nonneg
#print axioms growth_nonneg
#print axioms local_balance
#print axioms E_total
#print axioms E_rate
#print axioms growth_split
#print axioms growth_le
#print axioms ratio_rate
end ADM.Gowdy.Cross.Convex
