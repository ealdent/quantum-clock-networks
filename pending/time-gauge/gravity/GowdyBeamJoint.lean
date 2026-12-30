import GowdyBeamMinimum

/-! # Mean-square bounds for simultaneous readings of one physical projection measurement -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum Operator.Spectrum.Occupation
variable {e : HilbertBasis Balanced ℂ (↥fixed)} {x : fixed} {f g d : Balanced → ℝ}
  {h m c b : ℝ}

def prob (e : HilbertBasis Balanced ℂ (↥fixed)) (x : fixed) (z : Balanced) :=
  ‖⟪e z,x⟫_ℂ‖^2

theorem prob_nonneg (e : HilbertBasis Balanced ℂ (↥fixed)) (x : fixed) (z : Balanced) :
    0 ≤ prob e x z := sq_nonneg _

theorem risk_series (hi : Integrable (fun r => (h*r-m)^2) (Coordinates.law e f x)) :
    HasSum (fun z => prob e x z * (h*f z-m)^2) (risk (Coordinates.law e f x) h m) := by
  have hc : Continuous (fun r => (h*r-m)^2) := by fun_prop
  have hs := (Coordinates.integrable_iff _ _ _ hc).mp hi
  rw [risk,Coordinates.integral _ _ _ hc hs]
  have he : Summable (fun z => prob e x z * (h*f z-m)^2) := by
    simpa only [Real.norm_eq_abs,abs_pow,sq_abs,prob] using hs
  exact he.hasSum

theorem risk_of_series {D : ℝ}
    (hr : HasSum (fun z => prob e x z * (h*f z-m)^2) D) :
    Integrable (fun r => (h*r-m)^2) (Coordinates.law e f x) ∧
      risk (Coordinates.law e f x) h m = D := by
  have hc : Continuous (fun r => (h*r-m)^2) := by fun_prop
  have hi : Integrable (fun r => (h*r-m)^2) (Coordinates.law e f x) :=
    (Coordinates.integrable_iff _ _ _ hc).mpr (by
      simpa only [Real.norm_eq_abs,abs_pow,sq_abs,prob] using hr.summable)
  exact ⟨hi,(risk_series hi).unique hr⟩

theorem residual_sq {v q y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) (hu : y ≤ v-b-c*|q|)
    (hh : 0 ≤ h) (m : ℝ) :
    (h*y-0)^2 ≤ ((h*v-c*m)^2+(h*b)^2+(h*q-m)^2*c^2)*3 := by
  have he := mul_le_mul_of_nonneg_left (le_abs_self q) hc
  have hs : h*y ≤ h*(v-b-c*q) := mul_le_mul_of_nonneg_left (by linarith) hh
  rw [sub_zero]
  refine (pow_le_pow_left₀ (mul_nonneg hh hy) hs 2).trans ?_
  nlinarith only [sq_nonneg (h*v-c*m+h*b),sq_nonneg (h*v-c*m+(h*q-m)*c),
    sq_nonneg (h*b-(h*q-m)*c)]

theorem residual_risk (hx : ‖x‖ = 1) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hs : ∀ z, 0 ≤ d z ∧ d z ≤ f z - b - c*|g z|)
    (hf : Integrable (fun r => (h*r-c*m)^2) (Coordinates.law e f x))
    (hg : Integrable (fun r => (h*r-m)^2) (Coordinates.law e g x)) :
    Integrable (fun r => (h*r-0)^2) (Coordinates.law e d x) ∧
    risk (Coordinates.law e d x) h 0 ≤
      (risk (Coordinates.law e f x) h (c*m) + (h*b)^2 +
        risk (Coordinates.law e g x) h m * c^2)*3 := by
  have hn : HasSum (prob e x) 1 := by simpa only [hx,one_pow] using Coordinates.norm_sq e x
  have he := (((risk_series hf).add (hn.mul_right ((h*b)^2))).add
    ((risk_series hg).mul_right (c^2))).mul_right (3:ℝ)
  rw [one_mul] at he
  have hb (z : Balanced) :
      prob e x z * (h*d z-0)^2 ≤
        (prob e x z * (h*f z-c*m)^2 + prob e x z * (h*b)^2 +
        prob e x z * (h*g z-m)^2 * c^2)*3 := by
    apply (mul_le_mul_of_nonneg_left (residual_sq hc (hs z).1 (hs z).2 hh m)
      (prob_nonneg e x z)).trans
    exact le_of_eq (by ring)
  have hp := Summable.of_nonneg_of_le
    (fun z => mul_nonneg (prob_nonneg e x z) (sq_nonneg _)) hb he.summable
  have hv := risk_of_series hp.hasSum
  exact ⟨hv.1,hv.2.trans_le ((hp.tsum_le_tsum hb he.summable).trans_eq he.tsum_eq)⟩

#print axioms risk_series
#print axioms residual_risk

end ADM.Gowdy.Beam
