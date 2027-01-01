import VolumeLawIntegrate
import Mathlib.Analysis.Calculus.MeanValue

/-! # A real one-parameter group of first-circle boosts -/
noncomputable section
namespace ADM.Split.Finite.GNS.Boost
open Real TorusSpace VolumeLaw Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3000

/-- Rapidity t, with disk parameter tanh(t/2). -/
def u (t : ℝ) : ℝ := (exp t - 1) / (exp t + 1)

theorem valid (t : ℝ) : |u t| < 1 := by
  have h := exp_pos t
  have hp : 0 < exp t + 1 := by positivity
  rw [u,abs_lt,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

theorem u_zero : u 0 = 0 := by simp [u]

theorem u_neg (t : ℝ) : u (-t) = -u t := by
  have h := exp_pos t
  rw [u,u,exp_neg]
  field_simp
  ring

theorem u_smooth : ContDiff ℝ ∞ u :=
  (contDiff_exp.sub contDiff_const).div (contDiff_exp.add contDiff_const)
    (fun t => (by positivity : 0 < exp t + 1).ne')

private theorem cosh_scale (t : ℝ) : cosh t * (1-(u t)^2) = 1+(u t)^2 := by
  have h := exp_pos t
  rw [cosh_eq,exp_neg,u]
  field_simp
  ring

private theorem sinh_scale (t : ℝ) : sinh t * (1-(u t)^2) = 2*u t := by
  have h := exp_pos t
  rw [sinh_eq,exp_neg,u]
  field_simp
  ring

/-- Inverse Jacobian in angular coordinates. -/
def B (t x : ℝ) : ℝ := cosh t + sinh t * cos x

private theorem den_scale (t x : ℝ) :
    B t x * (1-(u t)^2) = den (u t) (cos x) := by
  rw [B,add_mul,mul_right_comm (sinh t),cosh_scale,sinh_scale]
  rfl

theorem B_jac (t x : ℝ) : B t x * jac (u t) 0 x = 1 := by
  rw [jac,sub_zero,← mul_div_assoc,den_scale,div_self (den_pos (valid t) x).ne']

theorem B_pos (t x : ℝ) : 0 < B t x := by
  apply pos_of_mul_pos_left _ (jac_pos (valid t) 0 x).le
  rw [B_jac]
  exact zero_lt_one

private theorem B_cos (t x : ℝ) :
    B t x * cos (angle (u t) 0 x) = cosh t * cos x + sinh t := by
  rw [angle,zero_add,sub_zero,boost_cos (valid t),←mul_div_assoc,
    div_eq_iff (den_pos (valid t) x).ne',←den_scale,
    mul_left_comm (cosh t * cos x + sinh t),add_mul (cosh t * cos x) (sinh t),
    mul_right_comm (cosh t),cosh_scale,sinh_scale]

theorem B_add (s t x : ℝ) : B (s+t) x = B s x * B t (angle (u s) 0 x) := by
  change B (s+t) x = B s x * (cosh t + sinh t * cos (angle (u s) 0 x))
  rw [mul_add,mul_left_comm (B s x) (sinh t),B_cos]
  simp only [B,cosh_add,sinh_add]
  ring

theorem jac_add (s t x : ℝ) :
    jac (u (s+t)) 0 x = jac (u t) 0 (angle (u s) 0 x) * jac (u s) 0 x := by
  apply mul_left_cancel₀ (B_pos (s+t) x).ne'
  rw [B_jac,B_add,mul_assoc,←mul_assoc (B t _),B_jac,one_mul,B_jac]

theorem angle_fix (t : ℝ) : angle (u t) 0 0 = 0 := by simp [angle,boost,tilt]

theorem angle_add (s t x : ℝ) :
    angle (u (s+t)) 0 x = angle (u t) 0 (angle (u s) 0 x) := by
  let g := fun y => angle (u (s+t)) 0 y - angle (u t) 0 (angle (u s) 0 y)
  have h (y : ℝ) : HasDerivAt g 0 y := by
    have k := (angle_deriv (valid (s+t)) 0 y).sub
      ((angle_deriv (valid t) 0 (angle (u s) 0 y)).comp y (angle_deriv (valid s) 0 y))
    rw [jac_add,sub_self] at k
    exact k
  have e := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt)
    (fun y => (h y).deriv) x 0
  exact sub_eq_zero.mp (show g x = 0 by rw [e]; simp [g,angle_fix])

theorem move_add (s t : ℝ) (p : Point) :
    move (u (s+t)) 0 p = move (u t) 0 (move (u s) 0 p) := by
  funext i
  by_cases hi : i = 0 <;> simp [move,hi,angle_add]

theorem move_fix (t : ℝ) : move (u t) 0 0 = 0 := by
  funext i
  simp [move,angle_fix]

#print axioms u
#print axioms valid
#print axioms u_zero
#print axioms u_neg
#print axioms u_smooth
#print axioms B
#print axioms B_jac
#print axioms B_pos
#print axioms B_add
#print axioms jac_add
#print axioms angle_fix
#print axioms angle_add
#print axioms move_add
#print axioms move_fix

end ADM.Split.Finite.GNS.Boost
