import Formal.ClockDualToneResult

/-!
Unit phases and the sign of a sine away from its zeros.
The stability threshold is the distance to the nearest
multiple of π.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real DualTone ClockTrials
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}

def spin (x : ℝ) := rotation x 1

theorem unit (x : ℝ) : ‖spin x‖ = 1 := Density.mod_one _ _
theorem add (x y : ℝ) : spin (x+y) = spin x * spin y := Density.add ..
theorem conj_spin (x : ℝ) : conj (spin x) = spin (-x) := flip_time ..
theorem power (x : ℝ) (n : ℕ) : spin x ^ n = spin (n*x) := Density.power ..
theorem components (x : ℝ) : (spin x).re = cos x ∧ (spin x).im = sin x := by
  simp only [spin,rotation,mul_one,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    and_self]

theorem no_zero (b : |y-x| < angle x) : 0 ∉ Set.uIcc (sin x) (sin y) := by
  intro l
  obtain ⟨s,w,g⟩ := intermediate_value_uIcc continuous_sin.continuousOn l
  obtain ⟨k,e⟩ := sin_eq_zero_iff.mp g
  have m := nearest x k
  rw [e] at m
  have a := abs_lt.mp b
  apply (abs_lt.mpr _ : |x-s| < angle x).not_ge m
  rcases Set.mem_uIcc.mp w with u|u <;> constructor <;> linarith [u.1,u.2]

theorem same_sign (b : |y-x| < angle x) : 0 < sin x * sin y := by
  have l := no_zero b
  rw [Set.mem_uIcc] at l
  rcases lt_trichotomy (sin x) 0 with a|a|a
  · exact mul_pos_of_neg_of_neg a (lt_of_not_ge fun g => l (Or.inl ⟨a.le,g⟩))
  · exact (l ((le_total (sin y) 0).imp (fun g => ⟨g,a.ge⟩) (fun g => ⟨a.le,g⟩)).symm).elim
  exact mul_pos a (lt_of_not_ge fun g => l (Or.inr ⟨g,a.le⟩))

end ClockNetwork.ToneRead
