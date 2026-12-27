import Formal.ClockLampTrialsClock
import Formal.ClockWindowCertPhase

/-!
Small integer operations to certify complex polynomials.
The last coordinate is the imaginary part. Arithmetic on
the real coefficients appears only in the soundness proofs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate

abbrev Gaussian := ℤ × ℤ

def plus : Gaussian → Gaussian → Gaussian
  | (a,b),(c,d) => (a+c,b+d)

def times : Gaussian → Gaussian → Gaussian
  | (a,b),(c,d) => (a*c-b*d,a*d+b*c)

def scale (d : ℤ) : Gaussian → Gaussian
  | (a,b) => (d*a,d*b)

def value (z : Gaussian) : ℂ := (z.1:ℂ) + z.2*Complex.I

def sq : Gaussian → ℤ
  | (a,b) => a*a + b*b

theorem plus_val (z w : Gaussian) : value (plus z w) = value z + value w := by
  simp [value,plus]
  ring

theorem times_val (z w : Gaussian) : value (times z w) = value z * value w := by
  apply Complex.ext <;> simp [value,times]

theorem scale_val (d : ℤ) (z : Gaussian) : value (scale d z) = d * value z := by
  simp [value,scale]
  ring

theorem norm_val (z : Gaussian) : ‖value z‖^2 = (sq z:ℝ) := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [value,sq,Complex.normSq_apply]

def frac (z : Gaussian) (d : ℤ) := value z / (d:ℂ)

theorem small_val {z : Gaussian} {d : ℤ} (h : 0 < d) (l : sq z ≤ d*d) :
    ‖frac z d‖ ≤ 1 := by
  rw [frac,norm_div,Complex.norm_intCast,div_le_iff₀ (by positivity),one_mul]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [norm_val,sq_abs,pow_two]
  exact_mod_cast l

end ClockNetwork.LampFilter
