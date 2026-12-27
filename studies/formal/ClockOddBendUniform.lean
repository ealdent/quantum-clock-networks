import Formal.ClockOddBendOrders

/-!
At span zero the scaled second derivative is a nonzero constant times the sum of two odd powers. Compactness gives one sign on a common interval for every fraction of the span.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddBend
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open scoped ComplexConjugate Matrix
open Filter Topology
open UnitaryClock (Model)
open OddLag (First center)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {p q f g : X → ℝ} {n k j m : ℕ} {s t a b c u v : ℝ}
variable {A B : ℝ × ℝ → ℂ} {R L : ℝ → ℝ} {z : ℂ}

theorem plain (h : First p f (k+1)) (r : Continuous L) :
    Factored (2*k+1) (fun s => OddLag.wave p f (L s.2*s.1)) (fun _ => 0) := by
  have q (t) : ((1:ℂ) * OddPower.polynomial p f (2*k+1) t).im = (0:ℝ) * t^(2*k+1) := by
    rw [one_mul,early h,zero_mul]
  simpa only [one_mul,zero_mul] using formula (by omega) q r

theorem slow (h : First p f (k+1)) (r : Continuous L) :
    Factored (2*k+1) (fun s => speed p f (L s.2*s.1)) (fun _ => 0) := by
  have q (t) : (Complex.I * OddPower.polynomial (tilt p f) f (2*k+1) t).im =
      (0:ℝ) * t^(2*k+1) := by rw [quiet h,zero_mul]
  simpa only [zero_mul,speed] using formula (by omega) q r

theorem main_term (h : First p f (k+1)) (r : Continuous L) :
    Factored (2*k+1) (fun s => accel p f (L s.2*s.1))
      (fun u => -coefficient p f k * L u^(2*k+1)) := by
  have q (t) : ((-1:ℂ) * OddPower.polynomial (tilt (tilt p f) f) f (2*k+1) t).im =
      -coefficient p f k * t^(2*k+1) := by
    rw [neg_one_mul,Complex.neg_im,OddPower.imaginary (shifted h),coefficient,neg_mul]
  simpa only [neg_one_mul,accel] using formula (by omega) q r

theorem curvature (h : First p f (k+1)) (w : ∑ i, p i = 1) :
    Factored (2*k+1) (fun s => curve p f s.1 (s.2*s.1))
      (fun u => -coefficient p f k * (u^(2*k+1)+(1-u)^(2*k+1))) := by
  have l : Continuous (fun u : ℝ => u) := continuous_id
  have r : Continuous (fun u : ℝ => 1-u) := continuous_const.sub continuous_id
  have y := mul (slow h l) (slow h r)
  have t := mul (sub (add (mul (main_term h l) (plain h r))
    (mul (plain h l) (main_term h r))) (add y y))
      (conjugate (plain h (continuous_const (y:=(1:ℝ)))))
  simpa only [curve,mul_zero,zero_mul,OddLag.zero w,Complex.one_re,map_one,one_mul,mul_one,
    add_zero,zero_add,neg_zero,sub_zero,sub_mul,mul_add] using t

end ClockNetwork.OddBend
