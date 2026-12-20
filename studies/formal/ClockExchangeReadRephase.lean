import Formal.ClockExchangeReadStationary

/-!
Applying the same diagonal unitary to both inputs before
the experiment conjugates their product by its tensor
square. Neither the signal nor stationarity changes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

variable {d : Z → ℂ}

omit [Fintype Z] in
theorem tag_unit (u : UnitPhases d) : UnitPhases (tag d) := by
  intro p
  simp [tag,u _]

omit [Fintype Z] in
theorem fixed_rotate (a : Stationary H ρ) (d : Z → ℂ) : Stationary H (rotate d ρ) :=
  fun i j b => a i j (right_ne_zero_of_mul (left_ne_zero_of_mul b))

omit [Fintype Z] in
theorem move_rotate (F : Z → ℝ) (ρ : Mat Z) (t : ℝ) (d : Z → ℂ) :
    shifted F (rotate d ρ) t = rotate d (shifted F ρ t) := by
  ext i j
  simp only [shifted,rotate]
  ring

omit [Fintype Z] in
theorem twin_rotate (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) (f : Bool) (d : Z → ℂ) :
    twins F (rotate d ρ) t s f = rotate (tag d) (twins F ρ t s f) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [twins,move_rotate,rotate,tag,Matrix.kronecker_apply,map_mul]
  ring

theorem same_signal (F : Z → ℝ) (ρ : Mat Z) (s : ℝ) (u : UnitPhases d) :
    contrast F (rotate d ρ) s = contrast F ρ s := by
  simp [contrast,signal,rotate,u _]

theorem same_win (h : State ρ) (a : Stationary H ρ) (F : Z → ℝ) (t s : ℝ) (f : Bool)
    (u : UnitPhases d) :
    win (reader H F s) F (rotate d ρ) t s f = (1+contrast F ρ s)/2 := by
  rw [success (rotate_state h u) (fixed_rotate a d),same_signal F ρ s u]

end ClockNetwork.ExchangeRead
