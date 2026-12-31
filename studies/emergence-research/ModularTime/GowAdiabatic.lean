import ModularTime.GowDrift

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 1200000

/-!
# First-order adiabatic momentum shear cancels the `O(h³)` `R'` driving term

In the 0th-order instantaneous oscillator (`b = 0`), the excess satisfies
`e(t) ≤ 2 e(s) + 2 C² h⁶`, so `budget p` propagates iff `p < 5` (`GowTimeLock`).

Adding the 1st-order adiabatic momentum shear
`b(z) = ½ r(z) correction h z = h³ / (8 z³ r(z)²)`
cancels the `O(h³)` `R'` term in the sheared excess
`e_ad(z) = r P + (Q - 2 b R + b² P)/r - 2` **identically** (`adLoad_deriv`),
while preserving nonnegativity from Heisenberg uncertainty (`adExcess_nonneg`).
(Proving a full `O(h⁸)` transport inequality and `p = 7` ceiling remains open;
numerical Bessel evolution in `verification/area_phase.py` exhibits `O(k⁻⁸)`
scaling for `e_ad`.)
-/

variable {s t h z : ℝ}

/-- First-order adiabatic momentum shear `b(z) = h³ / (8 z³ r(z)²)`. -/
def adShear (h z : ℝ) : ℝ := rate h z * correction h z / 2

theorem adShear_eq (h z : ℝ) : adShear h z = h^3 / (8 * z^3 * (rate h z)^2) := by
  have hr := rate_pos h z
  unfold adShear correction
  field_simp
  ring

theorem adShear_deriv (h : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (adShear h)
      ((-(h^2 / (4 * z^3 * rate h z)) * correction h z + rate h z * slopeW h z) / 2) z := by
  unfold adShear
  convert ((rate_deriv h hz).mul (correction_deriv h hz)).div_const 2 using 1
  ring

namespace Moments
variable (m : Moments h)

/-- First-order adiabatic sheared load `E_ad(z) = r P + (Q - 2 b R + b² P) / r`. -/
def adLoad (z : ℝ) : ℝ :=
  m.load z - correction h z * m.R z + (adShear h z)^2 / rate h z * m.P z

/-- First-order adiabatic sheared excess `e_ad(z) = E_ad(z) - 2`. -/
def adExcess (z : ℝ) : ℝ := m.adLoad z - 2

/-- Equivalence with the canonical sheared quadratic form
`r P + (Q - 2 b R + b² P) / r - 2`. -/
theorem adExcess_form (z : ℝ) :
    m.adExcess z =
      rate h z * m.P z +
        (m.Q z - 2 * adShear h z * m.R z + (adShear h z)^2 * m.P z) / rate h z - 2 := by
  have hr := rate_pos h z
  unfold adExcess adLoad load adShear
  field_simp
  ring

/-- Nonnegativity of the 1st-order adiabatic excess from Heisenberg uncertainty. -/
theorem adExcess_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ m.adExcess z := by
  have hr := rate_pos h z
  have hp := m.pos z hz
  have hheis := m.heis z hz
  set b := adShear h z
  set Qs := m.Q z - 2 * b * m.R z + b^2 * m.P z
  have hQs : 1 ≤ m.P z * Qs := by
    dsimp only [Qs]
    nlinarith [sq_nonneg (m.R z - b * m.P z)]
  have hQs_pos : 0 < Qs := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hQs) hp.le
  rw [m.adExcess_form z]
  have hprod : rate h z * m.P z * (Qs / rate h z) = m.P z * Qs := by field_simp
  have hsq : (rate h z * m.P z + Qs / rate h z)^2 ≥ 4 := by
    nlinarith only [hQs, hprod, sq_nonneg (rate h z * m.P z - Qs / rate h z)]
  have hpos : 0 < rate h z * m.P z + Qs / rate h z := by positivity
  nlinarith

/-- **Exact cancellation of the `O(h³)` `R'` term in `adLoad'`:**
the derivative of `adLoad` contains NO `R'` term at all; it consists of
`-slopeW h z * m.R z` plus `O(h⁵) R` and `O(h⁶) P` shear-squared terms
(whose non-oscillatory `O(h⁶)` contributions cancel at leading order). -/
theorem adLoad_deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt m.adLoad
      ((-slopeW h z + 2 * (adShear h z)^2 / (h * rate h z)) * m.R z +
        ((2 * adShear h z * ((-(h^2 / (4 * z^3 * rate h z)) * correction h z +
            rate h z * slopeW h z) / 2) * rate h z -
          (adShear h z)^2 * (-h^2 / (4 * z^3 * rate h z))) / (rate h z)^2) * m.P z) z := by
  have hr := rate_pos h z
  have hh := m.hp
  have hcoeff : HasDerivAt (fun w => (adShear h w)^2 / rate h w)
      ((2 * adShear h z * ((-(h^2 / (4 * z^3 * rate h z)) * correction h z +
          rate h z * slopeW h z) / 2) * rate h z -
        (adShear h z)^2 * (-h^2 / (4 * z^3 * rate h z))) / (rate h z)^2) z := by
    have hsq := (adShear_deriv h hz).fun_pow 2
    convert hsq.div (rate_deriv h hz) hr.ne' using 1
    ring
  have hterm := hcoeff.mul (m.dp z hz)
  have hfix := m.fixed_deriv hz
  unfold adLoad
  change HasDerivAt (fun w => m.fixed w + (adShear h w)^2 / rate h w * m.P w) _ z
  convert hfix.add hterm using 1
  field_simp
  ring

end Moments
end ModularTime.Gowdy
