import Formal.ClockSpectrumVieta

/-!
Divide a monic cubic by the factor from its first root. The two
remaining roots are the roots of the quadratic quotient.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

theorem degree_three (a b c x y z : ℝ)
    (h0 : x < y) (h1 : y < z)
    (r0 : q3 a b c x=0)
    (r1 : q3 a b c y=0)
    (r2 : q3 a b c z=0) :
    (∀ t, q3 a b c t=0 ↔ t=x ∨ t=y ∨ t=z) ∧
    x+y+z = -a ∧ x^2+y^2+z^2 = a^2-2*b := by
  have k (t : ℝ) : q3 a b c t = (t-x)*q2 (a+x) (b+(a+x)*x) t := by
    unfold q3 at *
    unfold q2
    linear_combination r0
  have j (t : ℝ) (m : x < t) (u' : q3 a b c t=0) :
      q2 (a+x) (b+(a+x)*x) t=0 := by
    rw [k] at u'
    exact (mul_eq_zero.mp u').resolve_left (sub_ne_zero.mpr (ne_of_gt m))
  obtain ⟨m,o,q⟩ := quadratic _ _ y z h1
    (j y h0 r1) (j z (by linarith) r2)
  refine ⟨?_,by linear_combination o,by linear_combination q⟩
  intro t
  rw [k,mul_eq_zero,sub_eq_zero,m]

end ClockNetwork.Spectrum
