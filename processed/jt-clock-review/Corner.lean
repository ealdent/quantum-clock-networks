import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Verification of the reduced real-variable identities in README.md.
   No assumption here about the validity of the gravitational action,
   the corner prescription or the quantum representation. -/
noncomputable section
open MeasureTheory Set

namespace JTReview

def density (P D : ℝ → ℝ) (z : ℝ) : ℝ :=
  -D z / (1+z^2) + 2*z*P z / (1+z^2)^2

theorem primitive {P : ℝ → ℝ} {d z : ℝ} (hp : HasDerivAt P d z) :
    HasDerivAt (fun x => -P x / (1+x^2))
      (-d / (1+z^2) + 2*z*P z / (1+z^2)^2) z := by
  have hn : (1+z^2 : ℝ) ≠ 0 := by positivity
  have h := hp.neg.div ((hasDerivAt_id' z).pow 2 |>.const_add (1:ℝ)) hn
  convert h using 1
  simp only [Pi.pow_apply, Pi.neg_apply]
  field_simp
  ring

theorem corner (b : ℝ) (P D : ℝ → ℝ)
    (hp : ∀ z ∈ uIcc 0 b, HasDerivAt P (D z) z)
    (hi : IntervalIntegrable (density P D) volume 0 b) :
    (∫ z in (0:ℝ)..b, density P D z) =
      -(P b - P 0) + P b * (b^2 / (1+b^2)) := by
  have hd : ∀ z ∈ uIcc 0 b, HasDerivAt (fun x => -P x / (1+x^2))
      (density P D z) z := fun z hz => primitive (hp z hz)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one]
  have hn : (1+b^2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem frame_term (z : ℝ) :
    HasDerivAt (fun x : ℝ => Real.log (1+x^2)/2) (z/(1+z^2)) z := by
  have hn : (1+z^2 : ℝ) ≠ 0 := by positivity
  have h := (((hasDerivAt_id' z).pow 2 |>.const_add (1:ℝ)).log hn).div_const 2
  convert h using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Change from affine fractions to another chart. The relabeling field H
    vanishes at the ends. D is the first derivative of the dilaton and
    its derivative is minus the stress T. -/
theorem relabel (b : ℝ) (D T H V : ℝ → ℝ)
    (hd : ∀ z ∈ uIcc 0 b, HasDerivAt D (-T z) z)
    (hh : ∀ z ∈ uIcc 0 b, HasDerivAt H (V z) z)
    (hz : H 0 = 0) (hb : H b = 0)
    (hi : IntervalIntegrable (fun z => T z * H z) volume 0 b)
    (hj : IntervalIntegrable (fun z => D z * V z) volume 0 b) :
    (∫ z in (0:ℝ)..b, -D z * V z) = -(∫ z in (0:ℝ)..b, T z * H z) := by
  have hp : ∀ z ∈ uIcc 0 b, HasDerivAt (fun x => D x * H x)
      (-(T z * H z) + D z * V z) z := by
    intro z h
    rw [← neg_mul]
    exact (hd z h).mul (hh z h)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hp (hi.neg.add hj)
  have hi2 : IntervalIntegrable (fun z => -(T z * H z)) volume 0 b := hi.neg
  rw [intervalIntegral.integral_add hi2 hj, intervalIntegral.integral_neg,
      hb, hz, mul_zero, mul_zero, sub_zero] at eq
  simp only [neg_mul, intervalIntegral.integral_neg]
  linarith only [eq]

#print axioms primitive
#print axioms corner
#print axioms frame_term
#print axioms relabel
end JTReview
