import Formal.ClockDualToneNear
import Formal.ClockDualToneParity

/-!
At irrational ratio with a quarter-cycle bias, the two
orientations never coincide exactly, but one curve lies
in the closure of the opposite family. This prevents
a pointwise strict advantage in any fresh-trial scheme.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}
variable {δ : ℝ}

theorem misses (h : Incommensurate r) (x : ℝ) : 0 < miss r (π/2) x := by
  by_contra! a
  have l : angle x = 0 := le_antisymm ((le_max_left ..).trans a) (angle_range _).1
  have b : angle (r*x+π/2) = 0 := le_antisymm ((le_max_right ..).trans a) (angle_range _).1
  obtain ⟨k,rfl⟩ := (angle_zero _).mp l
  obtain ⟨n,y⟩ := (angle_zero _).mp b
  have z : (2*k:ℤ) = 0 := by
    apply no_integer (n := 2*n-1) h
    apply mul_right_cancel₀ pi_pos.ne'
    push_cast
    linear_combination -2*y
  have g : k = 0 := by omega
  rw [g,Int.cast_zero,zero_mul,mul_zero,zero_add] at y
  have w : (2*n:ℤ) = 1 := by
    apply @Int.cast_injective ℝ _ _
    apply mul_right_cancel₀ pi_pos.ne'
    push_cast
    linarith
  omega

theorem no_advantage (a : ∀ ε : ℝ, 0 < ε → ∃ x, sin (miss r β x) < ε) :
    ¬ Better (oriented (pair r β)) Prod.snd := by
  intro b
  apply Bool.false_ne_true
  symm
  refine b.limit (ClockTrials.valid (valid r β)) (0,true) false (fun e m => ?_)
  obtain ⟨x,h⟩ := a e m
  refine ⟨(2*x,false),rfl,fun j s => ?_⟩
  rw [abs_sub_comm]
  apply (cap r β 0 (2*x) s j).trans
  rw [show ((0:ℝ)+2*x)/2 = x by ring]
  exact h.le

theorem irrational (d : 0 < r) (h : Incommensurate r) :
    Robust r (π/2) 0 ∧ (∀ β ε : ℝ, 0 < ε → ¬ Robust r β ε) ∧
      ∀ β, ¬ Better (oriented (pair r β)) Prod.snd := by
  refine ⟨(robust_iff d).mpr (fun x => ?_),fun β ε e a => ?_,
    fun β => no_advantage (fun _ m => near h β m)⟩
  · rw [mul_zero]
    exact sin_pos_of_pos_of_lt_pi (misses h _) ((miss_range ..).2.trans_lt (half_lt_self pi_pos))
  obtain ⟨x,l⟩ := near h β e
  linarith [(robust_iff d).mp a x]

end ClockNetwork.DualTone
