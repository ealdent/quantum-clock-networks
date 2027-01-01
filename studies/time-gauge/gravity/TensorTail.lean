import TensorDerivative
import HJClock
import ConeWKB

/-! # A single threshold in the selected graviton Gaussian

The sole bit used below is x > 1. A known spatial frequency, known
rate magnitude and fixed reference state are required for calibration.
-/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Quantum.HJ Quantum.HJ.Flow Set MeasureTheory
open scoped Real Topology Interval
set_option maxHeartbeats 990000

def baseDensity (x : ℝ) := (√π)⁻¹ * Real.exp (-x^2)

def survival (r : ℝ) := (∫ x in Ioi (0:ℝ), baseDensity x) -
  ∫ x in (0:ℝ)..r, baseDensity x

theorem survival_deriv (r : ℝ) : HasDerivAt survival (-baseDensity r) r := by
  have h : Continuous baseDensity := by unfold baseDensity; fun_prop
  exact ((h.integral_hasStrictDerivAt 0 r).hasDerivAt.const_sub _)

theorem survival_strict : StrictAnti survival := by
  apply strictAnti_of_deriv_neg
  intro r
  rw [(survival_deriv r).deriv,neg_lt_zero,baseDensity]
  positivity

theorem survival_eq {r : ℝ} (hr : 0 < r) :
    survival r = ∫ x in Ioi r, baseDensity x := by
  have hi : Integrable baseDensity := by
    have h := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul ((√π)⁻¹)
    simpa only [neg_one_mul,baseDensity] using h
  have hd : Disjoint (Ioc 0 r) (Ioi r) :=
    disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy
  have hu := setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn
  rw [Ioc_union_Ioi_eq_Ioi hr.le] at hu
  rw [survival,intervalIntegral.integral_of_le hr.le,hu,add_sub_cancel_left]

theorem scaled_tail {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi (1:ℝ), √(b/π) * Real.exp (-b*x^2)) = survival (√b) := by
  have h := Real.sqrt_pos.mpr hb
  have e (x : ℝ) : √(b/π) * Real.exp (-b*x^2) = √b * baseDensity (√b*x) := by
    rw [baseDensity,Real.sqrt_div hb.le,mul_pow,Real.sq_sqrt hb.le,neg_mul,div_eq_mul_inv,mul_assoc]
  simp_rw [e]
  rw [integral_const_mul,integral_comp_mul_left_Ioi baseDensity _ h,smul_eq_mul,
    mul_inv_cancel_left₀ h.ne',mul_one,survival_eq h]

variable {c k V W : ℝ}

theorem tensor_tail (hc : c ≠ 0) (hk : 0 < k) (V : ℝ) :
    tail (slice (tensor c k (datum c)) V) 1 =
      survival (√(curvature c k (datum c) V).im) := by
  have hp := width_pos c k (datum c) hc hk (damped hc) (time c V)
  have hm : mass (slice (tensor c k (datum c)) V) = 1 :=
    tensor_normalized hc hk (damped hc) V
  rw [tail,hm,div_one]
  simp only [slice,tensor,tensorWave,Gaussian.norm_sq]
  exact scaled_tail hp

#print axioms survival_strict
#print axioms tensor_tail
end ADM.Cone.Volume.WKB
