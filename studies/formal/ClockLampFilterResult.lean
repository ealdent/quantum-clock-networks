import Formal.ClockLampFilterParity

/-!
No numerical hypotheses remain on the filter. The
three rows of integers define a single nonadaptive
independent-copy experiment for either convention.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampReturn LampDirection
open scoped ComplexConjugate
variable {α β : ℂ} {a h t : ℝ} {f : Bool}

open LampTrials LampMirror

theorem certified (p : a*h = 864/125) :
    (experiment h decode 3920).calls = 109760 ∧
    ∀ μ ν, Calibrated μ ν a → ∀ t f b, 99/100 ≤
      (experiment h decode 3920).hit (column μ ν a t f b) (answer μ ν t f b) :=
  stated_count (margin p)

theorem direction (p : a*h = 864/125) (C : Calibrated α β a) (j : 0 < α.im) :
    99/100 ≤ (experiment h decode 3920).hit (column α β a t f true) f := by
  simpa only [answer,if_pos j,if_true] using (certified p).2 _ _ C t f true

theorem every_count (p : a*h = 864/125) {n : ℕ} (j : 0 < n) (C : Calibrated α β a)
    (t : ℝ) (f b : Bool) :
    1 - 28*Real.exp (-(n:ℝ)*(45/1000)^2) ≤
    (experiment h decode n).hit (column α β a t f b) (answer α β t f b) :=
  confidence (margin p) (by norm_num) j C t f b

end ClockNetwork.LampFilter
