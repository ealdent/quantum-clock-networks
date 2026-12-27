import Formal.ClockLampFilterFloor

/-!
Combine the deterministic filter gain, leakage and
signal size estimates. The sign test now has a fully
explicit error radius for the tabulated coefficients.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampReturn LampDirection
open scoped ComplexConjugate
variable {α β : ℂ} {a h t : ℝ} {f : Bool}

def allowed : Fin 3 → ℝ := ![16/100,55/100,70/100]

theorem room (m : Fin 3) :
    gain m * (45/1000) + 28/10^6 ≤ allowed m * minimum m := by
  fin_cases m <;> norm_num [gain,allowed,minimum]

theorem error (C : Calibrated α β a) (p : a*h = 864/125) {x : Fin 14 → ℝ}
    (l : Close x α β a h t f (45/1000)) (m : Fin 3) :
    ‖read m x - data α β a t f (target m)‖ ≤ allowed m * ‖data α β a t f (target m)‖ := by
  have e := noise m x (trace α β a h t f) l
  have r := WindowCert.across e (leakage C p m)
  exact (r.trans (room m)).trans (mul_le_mul_of_nonneg_left (magnitude_lower C.toSetting m)
    (by fin_cases m <;> norm_num [allowed]))

def product (x : Fin 14 → ℝ) := read 0 x * read 1 x * read 2 x

theorem known (C : Calibrated α β a) (p : a*h = 864/125) {x : Fin 14 → ℝ}
    (l : Close x α β a h t f (45/1000)) : classify α β (product x) = f :=
  robust C.toSetting (error C p l 0) (error C p l 1) (error C p l 2)

end ClockNetwork.LampFilter
