import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Real-variable identities behind three ways of holding matter fixed on
   one ray of the JT diamond. P is the dilaton along the ray, D its first
   derivative and T the stress, with D' = -T. Nothing here derives the
   gravitational action, the corner prescription or any quantum
   representation. -/
noncomputable section
open MeasureTheory Set

namespace JTAnchor

/-- Stress weighted by a field W. V is the derivative of W and A the
    derivative of V. Two integrations by parts leave dilaton terms only. -/
theorem weight (b : ℝ) (P D T W V A : ℝ → ℝ)
    (hp : ∀ z ∈ uIcc 0 b, HasDerivAt P (D z) z)
    (hd : ∀ z ∈ uIcc 0 b, HasDerivAt D (-T z) z)
    (hw : ∀ z ∈ uIcc 0 b, HasDerivAt W (V z) z)
    (hv : ∀ z ∈ uIcc 0 b, HasDerivAt V (A z) z)
    (i1 : IntervalIntegrable (fun z => W z * T z) volume 0 b)
    (i2 : IntervalIntegrable (fun z => V z * D z) volume 0 b)
    (i3 : IntervalIntegrable (fun z => A z * P z) volume 0 b) :
    (∫ z in (0:ℝ)..b, W z * T z) =
      -(W b * D b - W 0 * D 0) + (V b * P b - V 0 * P 0) - ∫ z in (0:ℝ)..b, A z * P z := by
  have n1 : IntervalIntegrable (fun z => -(W z * T z)) volume 0 b := i1.neg
  have h1 : ∀ z ∈ uIcc 0 b, HasDerivAt (fun x => W x * D x) (V z * D z + -(W z * T z)) z := by
    intro z h
    have := (hw z h).mul (hd z h)
    convert this using 1
    ring
  have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (i2.add n1)
  have h2 : ∀ z ∈ uIcc 0 b, HasDerivAt (fun x => V x * P x) (A z * P z + V z * D z) z :=
    fun z h => (hv z h).mul (hp z h)
  have e2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (i3.add i2)
  rw [intervalIntegral.integral_add i2 n1, intervalIntegral.integral_neg] at e1
  rw [intervalIntegral.integral_add i3 i2] at e2
  linarith

/-- **The gain is the corner slope plus the boost weight.** The rise of
    the dilaton along a ray equals its logarithmic slope at the corner
    plus the stress weighted by distance from the tip. -/
theorem gain (b : ℝ) (P D T : ℝ → ℝ)
    (hp : ∀ z ∈ uIcc 0 b, HasDerivAt P (D z) z)
    (hd : ∀ z ∈ uIcc 0 b, HasDerivAt D (-T z) z)
    (i1 : IntervalIntegrable (fun z => z * T z) volume 0 b)
    (i2 : IntervalIntegrable D volume 0 b) :
    P b - P 0 = b * D b + ∫ z in (0:ℝ)..b, z * T z := by
  have j2 : IntervalIntegrable (fun z => (1:ℝ) * D z) volume 0 b := by simpa using i2
  have j3 : IntervalIntegrable (fun z => (0:ℝ) * P z) volume 0 b := by simp
  have w := weight b P D T (fun z => z) (fun _ => 1) (fun _ => 0) hp hd
    (fun z _ => hasDerivAt_id' z) (fun z _ => hasDerivAt_const z 1) i1 j2 j3
  simp at w
  linarith

/-- The stress weighted by q (1 - q), the weight that keeps both ends of
    the ray in place, is twice the mean dilaton minus its two end values. -/
theorem modular (P D T : ℝ → ℝ)
    (hp : ∀ z ∈ uIcc (0:ℝ) 1, HasDerivAt P (D z) z)
    (hd : ∀ z ∈ uIcc (0:ℝ) 1, HasDerivAt D (-T z) z)
    (i1 : IntervalIntegrable (fun z => z * (1 - z) * T z) volume 0 1)
    (i2 : IntervalIntegrable (fun z => (1 - 2 * z) * D z) volume 0 1)
    (i3 : IntervalIntegrable P volume 0 1) :
    (∫ z in (0:ℝ)..1, z * (1 - z) * T z) = 2 * (∫ z in (0:ℝ)..1, P z) - P 0 - P 1 := by
  have hw : ∀ z ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * z) z := by
    intro z _
    have := (hasDerivAt_id' z).mul ((hasDerivAt_id' z).const_sub 1)
    convert this using 1
    ring
  have hv : ∀ z ∈ uIcc (0:ℝ) 1, HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) z := by
    intro z _
    have := ((hasDerivAt_id' z).const_mul 2).const_sub 1
    convert this using 1
    ring
  have j3 : IntervalIntegrable (fun z => (-2:ℝ) * P z) volume 0 1 := i3.const_mul (-2)
  have w := weight 1 P D T (fun z => z * (1 - z)) (fun z => 1 - 2 * z) (fun _ => -2)
    hp hd hw hv i1 i2 j3
  rw [intervalIntegral.integral_const_mul] at w
  norm_num at w
  linarith

/-- The map between the fraction of a ray measured from one tip and the
    fraction of the paired side measured from the other tip. -/
def mob (lam q : ℝ) : ℝ := lam * q / (1 - q + lam * q)

/-- The tangent subtraction rule in the form used for the two tips. For
    size b the two fractions are related by `mob` at 1 + b². -/
theorem tips (b q : ℝ) (hb : b ≠ 0) (hq : 0 ≤ q) :
    1 - ((b - b * q) / (1 + b * (b * q))) / b = mob (1 + b ^ 2) q := by
  have p : 0 ≤ b ^ 2 * q := mul_nonneg (sq_nonneg b) hq
  have h : (1 + b ^ 2 * q : ℝ) ≠ 0 := by linarith
  have e1 : 1 + b * (b * q) = 1 + b ^ 2 * q := by ring
  have e2 : 1 - q + (1 + b ^ 2) * q = 1 + b ^ 2 * q := by ring
  unfold mob
  rw [e1, e2]
  field_simp
  ring

/-- The odds q / (1 - q) are multiplied by the parameter. -/
theorem odds (lam q : ℝ) (h : 1 - q + lam * q ≠ 0) (hq : 1 - q ≠ 0) :
    mob lam q / (1 - mob lam q) = lam * (q / (1 - q)) := by
  have e : 1 - mob lam q = (1 - q) / (1 - q + lam * q) := by
    unfold mob
    field_simp
    ring
  rw [e]
  unfold mob
  field_simp

/-- The maps compose by multiplying their parameters. They form one flow
    in the logarithm of the parameter. -/
theorem compose (lam mu q : ℝ) (h1 : 1 - q + mu * q ≠ 0) (h2 : 1 - q + lam * mu * q ≠ 0) :
    mob lam (mob mu q) = mob (lam * mu) q := by
  have e : 1 - mob mu q + lam * mob mu q = (1 - q + lam * mu * q) / (1 - q + mu * q) := by
    unfold mob
    field_simp
    ring
  have e' : mob lam (mob mu q) = lam * mob mu q / (1 - mob mu q + lam * mob mu q) := rfl
  rw [e', e]
  unfold mob
  field_simp

/-- Velocity of the flow in its parameter: q (1 - q) at the image point,
    divided by the parameter. -/
theorem velocity (lam q : ℝ) (hl : lam ≠ 0) (h : 1 - q + lam * q ≠ 0) :
    HasDerivAt (fun l => mob l q) (mob lam q * (1 - mob lam q) / lam) lam := by
  have hnum : HasDerivAt (fun l : ℝ => l * q) q lam := by
    simpa using (hasDerivAt_id' lam).mul_const q
  have hden : HasDerivAt (fun l : ℝ => 1 - q + l * q) q lam := by
    simpa using hnum.const_add (1 - q)
  have := hnum.div hden h
  convert this using 1
  unfold mob
  field_simp

/-- Rate at which the logarithm of the parameter 1 + e^{2s} changes with
    the clock reading s. It is 0 for small diamonds and 2 for large ones. -/
theorem rate (s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.log (1 + Real.exp (2 * x)))
      (2 * Real.exp (2 * s) / (1 + Real.exp (2 * s))) s := by
  have hpos : (1 + Real.exp (2 * s) : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
    simpa using (hasDerivAt_id' s).const_mul 2
  have h3 := ((h1.exp).const_add 1).log hpos
  convert h3 using 1
  ring

#print axioms weight
#print axioms gain
#print axioms modular
#print axioms tips
#print axioms odds
#print axioms compose
#print axioms velocity
#print axioms rate
end JTAnchor
