import Formal.ClockDensityCharacters

/-!
A shifted difference removes one frequency, even if some
frequencies coincide or two phases agree at the chosen step.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open Density Storage
variable {Y : Type} {ω : Y → ℝ} {c : Y → ℂ}

def signal (S : Finset Y) (ω : Y → ℝ) (c : Y → ℂ) (t : ℝ) :=
  ∑ j ∈ S, c j * rotation (ω j) t

def residual (ω : Y → ℝ) (c : Y → ℂ) (j : Y) (h : ℝ) (i : Y) :=
  c i * (rotation (ω i) h - rotation (ω j) h)

theorem shift (x t h : ℝ) : rotation x (t+h) = rotation x t * rotation x h := by
  simp only [rotation,mul_add,add_mul,Complex.ofReal_add,Complex.exp_add]

theorem difference [DecidableEq Y] (S : Finset Y) (ω : Y → ℝ) (c : Y → ℂ)
    (j : Y) (a : j ∉ S) (t h : ℝ) :
    signal (insert j S) ω c (t+h) - signal (insert j S) ω c t * rotation (ω j) h =
      signal S ω (residual ω c j h) t := by
  unfold signal
  rw [sum_mul,← sum_sub_distrib,sum_insert a,shift (ω j),← mul_assoc,sub_self,zero_add]
  apply sum_congr rfl
  intro i _
  rw [shift,residual]
  ring

end ClockNetwork.Onset
