import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Funnel
open Real Set MeasureTheory

def f (a r : ℝ) := ((r+a)*log (r+a) + (r-a)*log (r-a))/2
def cap (a c r : ℝ) := f a r - f c r
def width (a c r : ℝ) := log ((r^2-c^2)/(r^2-a^2))/2
def H (p : ℝ) := -(p*log p+(1-p)*log (1-p))

theorem derivative (a r : ℝ) (ha : 0 ≤ a) (h : a < r) :
    HasDerivAt (f a) (1+log (r^2-a^2)/2) r := by
  have h1 : 0 < r+a := by linarith
  have h2 : 0 < r-a := by linarith
  have hp := (hasDerivAt_id' r).add_const a
  have hm := (hasDerivAt_id' r).sub_const a
  have z := ((hp.mul (hp.log h1.ne')).add (hm.mul (hm.log h2.ne'))).div_const 2
  rw [show r^2-a^2=(r+a)*(r-a) by ring,log_mul h1.ne' h2.ne']
  convert z using 1
  field_simp
  ring

theorem change (a c r : ℝ) (hc : 0 ≤ c) (ca : c < a) (ra : a < r) :
    HasDerivAt (fun x => -cap a c x) (width a c r) r := by
  have t := ((derivative a r (by linarith) ra).sub (derivative c r hc (by linarith))).neg
  have h1 : 0 < r^2-c^2 := by nlinarith
  have h2 : 0 < r^2-a^2 := by nlinarith
  unfold width
  rw [log_div h1.ne' h2.ne']
  convert t using 1
  ring

theorem integral (a c R T : ℝ) (hc : 0 ≤ c) (ca : c < a) (ra : a < R)
    (rt : R ≤ T) :
    (∫ r in R..T, width a c r) = cap a c R - cap a c T := by
  have h (x : ℝ) (hx : x ∈ uIcc R T) : a < x := by
    rw [uIcc_of_le rt] at hx
    exact ra.trans_le hx.1
  have hn (x : ℝ) (hx : x ∈ uIcc R T) : x^2-a^2 ≠ 0 :=
    (show 0 < x^2-a^2 by nlinarith [h x hx]).ne'
  have w : ContinuousOn (width a c) (uIcc R T) := by
    unfold width
    apply ContinuousOn.div_const
    apply ContinuousOn.log
    · exact ContinuousOn.div (by fun_prop) (by fun_prop) hn
    · intro x hx
      exact div_ne_zero (show 0 < x^2-c^2 by nlinarith [h x hx]).ne' (hn x hx)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => change a c x hc ca (h x hx)) w.intervalIntegrable]
  ring

theorem convex (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    y-x+(y-x)*log x ≤ y*log y-x*log x := by
  have h := log_le_sub_one_of_pos (show 0 < x/y by positivity)
  rw [log_div hx.ne' hy.ne'] at h
  have b := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hy.ne'] at b
  linarith

theorem nonneg (a c r : ℝ) (hc : 0 ≤ c) (ca : c < a) (ra : a < r) :
    0 ≤ cap a c r := by
  have ht := convex (r+c) (r+a) (by linarith) (by linarith)
  have hn := convex (r-c) (r-a) (by linarith) (by linarith)
  have p := log_le_log (show 0 < r-c by linarith) (show r-c ≤ r+c by linarith)
  unfold cap f
  linarith [mul_le_mul_of_nonneg_left p (sub_nonneg.mpr ca.le)]

theorem horizon (a c : ℝ) (hc : 0 ≤ c) (ca : c < a) :
    cap a c a = a * H ((a-c)/(2*a)) := by
  have ha : 0 < a := by linarith
  have d : 1-(a-c)/(2*a)=(a+c)/(2*a) := by field_simp; ring
  unfold cap f H
  rw [sub_self,zero_mul,d,log_div (by linarith) (by positivity),
    log_div (by linarith) (by positivity),show a+a=2*a by ring]
  field_simp
  ring

/-- Large-radius budget from an elementary log upper bound. -/
theorem tail (a c r : ℝ) (hc : 0 ≤ c) (ca : c < a) (ra : a < r) :
    cap a c r ≤ (a-c)*a/(r-a) := by
  have p : 0 < r+a := by linarith
  have m : 0 < r-a := by linarith
  have ht := convex (r+a) (r+c) p (by linarith)
  have hn := convex (r-a) (r-c) m (by linarith)
  have k := log_le_sub_one_of_pos (div_pos p m)
  rw [log_div p.ne' m.ne', show (r+a)/(r-a)-1=2*a/(r-a) by field_simp; ring] at k
  have h := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr ca.le)
  unfold cap f
  rw [← mul_div_assoc,show (a-c)*(2*a) = 2*((a-c)*a) by ring, mul_div_assoc] at h
  linarith

#print axioms derivative
#print axioms change
#print axioms integral
#print axioms convex
#print axioms nonneg
#print axioms horizon
#print axioms tail
end Funnel
