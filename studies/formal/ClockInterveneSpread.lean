import Formal.ClockInterveneResidual
import Formal.ClockInterveneHistory

/-! The signal bounds the residual from any assigned energy, even for a
collection of subnormalized vectors with different assigned energies. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open StillModel StillModel.Site StillGround Finset Complex
open scoped ComplexConjugate

def miss (f : Vector) (a : ℝ) : Vector := device f - (a : ℂ) • f

theorem pure_comm (f : Vector) (a : ℝ) (x y : Bits) :
    comm (dm f) x y = miss f a x * conj (f y) - f x * conj (miss f a y) := by
  change device (fun z => f z * conj (f y)) x -
      device (fun z => f x * conj (f z)) y = _
  rw [show (fun z => f z * conj (f y)) = fun z => conj (f y) * f z by funext z; ring,
    scale_device,scale_device (f x) (fun z => conj (f z)),conj_H]
  simp only [miss, Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,conj_ofReal]
  ring

def allowance (f : Vector) (a t : ℝ) (x : Bits) :=
  normSq (miss f a x) + t^2 * normSq (f x)

theorem local_defect (f : Vector) (a t : ℝ) (ht : 0 ≤ t) (x y : Bits) :
    2 * t * ‖comm (dm f) x y‖ ≤ allowance f a t x + allowance f a t y := by
  rw [pure_comm f a]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ 2*t)).trans ?_
  simp only [allowance,normSq_eq_norm_sq,norm_mul,norm_conj]
  nlinarith [sq_nonneg (‖miss f a x‖ - t*‖f y‖),sq_nonneg (‖miss f a y‖ - t*‖f x‖)]

theorem packet_defect (f : Vector) (a t : ℝ) (ht : 0 ≤ t) (e : Bool) :
    t * defect (dm f) e ≤ 177870 * (StillGround.mass (miss f a) + t^2 * StillGround.mass f) := by
  have h : 2 * t * defect (dm f) e ≤ 2 * 177870 * ∑ x, allowance f a t x := by
    refine le_trans ?_ (weighted_cost e (allowance f a t) fun x => by
      simp only [allowance,normSq_eq_norm_sq]; positivity)
    simp only [defect,mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (local_defect f a t ht x y) (cost_nonneg e x y)
  simp only [allowance,sum_add_distrib,← mul_sum] at h
  unfold StillGround.mass
  linarith

def tilt (f : Vector) (i j : Bool) :=
  (born (dm f) (accept i j)).re - StillGround.mass f / 2

theorem estimate_tilt (f : Vector) (i j : Bool) :
    2 * |tilt f i j| ≤ ‖∑ x, dm f x (reflectBits (i ^^ j) x)‖ := by
  let z := sign i * ∑ x, dm f x (reflectBits (i ^^ j) x)
  have tr : ∑ x, dm f x x = (StillGround.mass f : ℂ) :=
    by simp only [dm,StillGround.mass,mul_conj,ofReal_sum]
  have h : tilt f i j = z.re/2 := by
    rw [tilt,parity_rate,tr]
    change ((↑(StillGround.mass f) + z) / 2 : ℂ).re - _ = _
    rw [div_ofNat_re,add_re,ofReal_re]
    ring
  have b := abs_re_le_norm z
  rw [show ‖z‖ = _ from norm_mul (sign i) _,sign_norm,one_mul] at b
  rw [h,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem tilt_bound (f : Vector) (a t : ℝ) (ht : 0 ≤ t) (i j : Bool) :
    2 * 28764 * t * |tilt f i j| ≤
      177870 * (StillGround.mass (miss f a) + t^2 * StillGround.mass f) := by
  refine le_trans ?_ (packet_defect f a t ht (i ^^ j))
  have k := (mul_le_mul_of_nonneg_left (estimate_tilt f i j)
    (by norm_num : (0:ℝ) ≤ 28764)).trans (trace_estimate (dm f) (i ^^ j))
  linarith [mul_le_mul_of_nonneg_left k ht]

end ClockNetwork.Intervene.Relay
