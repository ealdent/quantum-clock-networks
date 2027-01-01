import ModularTime.AreaWindowSlopes
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! A divided-power comparison for the robust estimation problem
with a moment of order 1+a. The case a=1 includes equality. -/
noncomputable section
namespace ModularTime.Gowdy.Moment
open Real Set
set_option maxHeartbeats 2050000
variable {x y a b : ℝ}

theorem sinh_ratio (ha : 0 < a) (hb : a ≤ b) (hx : 0 ≤ x) :
    b*sinh (a*x) ≤ a*sinh (b*x) := by
  have hp := ha.trans_le hb
  have h := Window.increasing (convex_Icc 0 x)
    (f:=fun z => a*sinh (b*z)-b*sinh (a*z))
    (g:=fun z => a*(cosh (b*z)*(b*1))-b*(cosh (a*z)*(a*1)))
    (fun z _ => ((((hasDerivAt_id' z).const_mul b).sinh).const_mul a).fun_sub
      ((((hasDerivAt_id' z).const_mul a).sinh).const_mul b)) (by
        intro z hz
        have hm : cosh (a*z) ≤ cosh (b*z) := by
          rw [cosh_le_cosh,abs_of_nonneg (mul_nonneg ha.le hz.1),
            abs_of_nonneg (mul_nonneg hp.le hz.1)]
          exact mul_le_mul_of_nonneg_right hb hz.1
        linarith only [mul_le_mul_of_nonneg_left hm (mul_pos ha hp).le])
  simpa using h (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

theorem divided (hx : 0 < x) (hy : 0 < y) (p : ℝ) :
    x^p-y^p = 2*exp (p*((log x+log y)/2))*sinh (p*((log x-log y)/2)) := by
  rw [rpow_def_of_pos hx,rpow_def_of_pos hy,sinh_eq]
  have h1 : exp (log x*p) = exp (p*((log x+log y)/2))*exp (p*((log x-log y)/2)) := by
    rw [← exp_add]; congr 1; ring
  have h2 : exp (log y*p) = exp (p*((log x+log y)/2))*exp (-(p*((log x-log y)/2))) := by
    rw [← exp_add]; congr 1; ring
  rw [h1,h2]
  ring

theorem power_gap (hy : 0 < y) (hl : y ≤ x) (ha : a ∈ Ioc (0:ℝ) 1) :
    (1+a)*y*x*(x^a-y^a)*(x^a+y^a)^2 ≤
    2*a*x^a*y^a*(x+y)*(x*x^a-y*y^a) := by
  have hx := hy.trans_le hl
  have hu := rpow_pos_of_pos hx a
  have hv := rpow_pos_of_pos hy a
  have hh := ha.1
  let w := (log x+log y)/2
  let H := exp ((1-a)*w)
  have hp : 0 < H := exp_pos _
  have hi : H^2*(x^a*y^a) = x*y := by
    unfold H w
    rw [rpow_def_of_pos hx,rpow_def_of_pos hy,sq,← exp_add,← exp_add,← exp_add,
      show (1-a)*((log x+log y)/2)+(1-a)*((log x+log y)/2)+(log x*a+log y*a)
        = log x+log y by ring,exp_add,exp_log hx,exp_log hy]
  have hc : y*x^a ≤ x*y^a := by
    have h := rpow_le_rpow_of_exponent_le ((one_le_div hy).mpr hl) ha.2
    rw [div_rpow hx.le hy.le,rpow_one,div_le_div_iff₀ hv hy] at h
    rwa [mul_comm y]
  have hdiff : 0 ≤ x*x^a-y*y^a :=
    sub_nonneg.mpr (mul_le_mul hl (rpow_le_rpow hy.le hl ha.1.le) hv.le hx.le)
  have hj : H*(x^a+y^a) ≤ x+y := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    apply le_of_mul_le_mul_right _ (mul_pos hu hv)
    linarith only [mul_nonneg hdiff (sub_nonneg.mpr hc),congrArg (· * (x^a+y^a)^2) hi]
  have hs := sinh_ratio (show 0 < 2*a by positivity)
    (show 2*a ≤ 1+a by linarith only [ha.2])
    (div_nonneg (sub_nonneg.mpr (log_le_log hy hl)) (by norm_num : (0:ℝ) ≤ 2))
  have hq : (1+a)*H*((x^a)^2-(y^a)^2) ≤ 2*a*(x*x^a-y*y^a) := by
    have he : H*exp ((2*a)*w) = exp ((1+a)*w) := by
      unfold H
      rw [← exp_add]; congr 1; ring
    rw [← rpow_natCast,← rpow_natCast,← rpow_mul hx.le,← rpow_mul hy.le]
    norm_num only [Nat.cast_ofNat]
    rw [mul_comm a 2,divided hx hy]
    have hd := divided hx hy (1+a)
    rw [rpow_add hx,rpow_add hy,rpow_one,rpow_one] at hd
    rw [hd]
    unfold w at he
    rw [show ∀ u v : ℝ, (1+a)*H*(2*u*v) = 2*(1+a)*(H*u)*v by intros; ring,he]
    linarith only [mul_le_mul_of_nonneg_left hs (exp_pos ((1+a)*((log x+log y)/2))).le]
  have h1 := mul_le_mul hq hj (mul_pos hp (add_pos hu hv)).le
    (mul_nonneg (mul_pos (by norm_num) hh).le hdiff)
  apply le_trans _ (show x^a*y^a*(2*a*(x*x^a-y*y^a)*(x+y)) =
    2*a*x^a*y^a*(x+y)*(x*x^a-y*y^a) by ring).le
  apply le_trans _ (mul_le_mul_of_nonneg_left h1 (mul_pos hu hv).le)
  rw [mul_assoc (1+a) y x,mul_comm y x,← hi]
  exact le_of_eq (by ring)

end ModularTime.Gowdy.Moment
