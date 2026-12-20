import Formal.ClockSeparableClockCurve

/-!
Pass from pure-state oscillations to density matrices.
The nonnegative weights need not sum to one, so the
columns of a density-matrix factor can be used as well.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}
variable {w : I → ℝ} {v : I → Joint → ℂ} {m : ℝ} {z : Bool → ℂ}

def mass (w : I → ℝ) (v : I → Joint → ℂ) := ∑ i, w i * weight (code (v i))
def tones (w : I → ℝ) (v : I → Joint → ℂ) (j : Bool) :=
  ∑ i, (w i : ℂ) * amplitude (code (v i)) j

theorem waves (r : ℝ) (w : I → ℝ) (v : I → Joint → ℂ) :
    Fits r (density w v) (mass w v) (tones w v) := by
  intro j s
  rw [integrate,wave,mass,tones,mul_sum,Complex.re_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  rw [formula,amplitude,mul_left_comm _ (w i:ℂ) _,Complex.re_ofReal_mul,
    mul_left_comm _ (2:ℂ) _]
  simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat]
  ring

theorem triangle (p : ∀ i, 0 ≤ w i) (v : I → Joint → ℂ) (j : Bool) :
    ‖tones w v j‖ ≤ ∑ i, w i * ‖amplitude (code (v i)) j‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun i _ => by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p i)]

theorem each (p : ∀ i, 0 ≤ w i) (v : I → Joint → ℂ) (j : Bool) :
    ‖tones w v j‖ ≤ mass w v :=
  (triangle p v j).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (single _ j) (p i))

theorem small {a b : Site → ℂ} (h : weight a = 1) (g : weight b = 1) :
    size (code (Apparatus.product a b)) ≤ 1 := by
  calc
    _ ≤ ∑ i, (Complex.normSq (a i) + Complex.normSq (b i))/2 := by
      apply sum_le_sum
      intro i _
      rw [code,Apparatus.product,norm_mul,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
      nlinarith [sq_nonneg (‖a i‖ - ‖b i‖)]
    _ = 1 := by rw [← sum_div,sum_add_distrib,← weight,← weight,h,g];norm_num

end ClockNetwork.SeparableClock
