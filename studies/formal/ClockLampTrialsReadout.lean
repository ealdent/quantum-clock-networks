import Formal.ClockLampTrialsSchedule

/-!
One fully specified statistical implementation of a
robust 14-contrast decoder, using both outcomes at all
28 choices of preparation and setting.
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

abbrev Decoder (Y : Type) := (Fin 14 → ℝ) → Y

def experiment (h : ℝ) (D : Decoder Y) (n : ℕ) :=
  schedule (fun i : Fin 14 => i.val*h) D n (List.finRange 14) 0

def loss (n : ℕ) (ε : ℝ) := 28*Real.exp (-(n:ℝ)*ε^2)

theorem budget (D : Decoder Y) (h : ℝ) (n : ℕ) :
    (experiment h D n).calls = 28*n := by
  rw [experiment,cost,List.length_finRange]
  ring

def margin (a h ε : ℝ) (D : Decoder Y) (P : LampMirror.Task Y) :=
  ∀ μ ν, Calibrated μ ν a → ∀ t f b x,
    (∀ i : Fin 14, |x i - observed μ ν a h t f b i.val| ≤ ε) → D x = P μ ν t f b

theorem confidence {D : Decoder Y} {n : ℕ} (w : margin a h ε D P)
    (e : 0 < ε) (j : 0 < n) (C : Calibrated α β a) (t : ℝ) (f b : Bool) :
    1 - loss n ε ≤ (experiment h D n).hit (column α β a t f b) (P α β t f b) := by
  let s := fun i : Fin 14 => i.val*h
  have d : ∀ x, (∀ i, |x i - values s (column α β a t f b) i| ≤ ε) →
      D x = P α β t f b := by
    intro x p
    apply w _ _ C
    exact fun i => by rw [columns];exact p i
  have z := accuracy s D (valid C t f b) j e _ d (List.finRange 14) 0
    (fun i g => (g (List.mem_finRange i)).elim)
  rw [List.length_finRange] at z
  apply le_trans _ z
  unfold loss
  norm_num
  linarith

end ClockNetwork.LampTrials
