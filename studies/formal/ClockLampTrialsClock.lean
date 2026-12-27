import Formal.ClockLampTrialsResult

/-!
Operational consequences for the two stationary lamp
inputs. The explicit numerical trial count is conditional
on the stated error margin of the chosen decoder.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open LampReturn LampMirror
variable {a h ε : ℝ} {α β : ℂ} {Y Z : Type}
open LampDirection
variable {x y : Bool → ℝ → ℝ} {P : LampMirror.Task Y}

theorem stated_count {D : Decoder Y} (m : margin a h (45/1000) D P) :
    (experiment h D 3920).calls = 109760 ∧
    ∀ μ ν, Calibrated μ ν a → ∀ t f b, 99/100 ≤
      (experiment h D 3920).hit (column μ ν a t f b) (P μ ν t f b) := by
  refine ⟨by rw [budget],fun _ _ C t f b => ?_⟩
  have r := (threshold 3920).mpr le_rfl
  exact (show 99/100 ≤ 1 - loss 3920 (45/1000) by linarith).trans
    (confidence m (by norm_num) (by decide) C t f b)

theorem calibrated (C : Calibrated α β a) (d : Resolved a h) :
    Reliable a h (fun μ _ _ f b => parity α μ f b) ∧
    (∀ D : Process Bool, ∃ t f b, ∀ n,
      (D.step n).hit (column α β a t f b) f ≤ 1/2) :=
  ⟨reliable (invariant_bit C d),hidden_label C⟩

theorem reachable (a h : ℝ) (l : a*h = 864/125) (C : Calibrated α β a)
    (P : LampMirror.Task Y) :
    Better a P ↔ Reliable a h P := by
  have z := LampTrials.complete C (resolved l) P
  exact z.1.trans z.2.symm

end ClockNetwork.LampTrials
