import Formal.ClockApparatusLow
import Formal.ClockApparatusPullback

/-!
Invert the two upper bounds. A fixed nonzero charge
forces the energy variance to diverge as the target
shortfall shrinks to zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Offset Flag
variable (r : Reference Y) (p : Offset.Top) (a : ℝ) (φ ψ : Source d)
variable {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)
variable (Q : Meter d (Flag.Window d)) (t : permitted r a φ ψ P Q)
variable (η : ℝ)
variable {b ε : ℝ} (g : a ≠ 0) (h₀ : 0 ≤ b) (h₁ : b ≤ 1)

def eventCharge (b : ℝ) := b*factor η/5 * (2*a^2*(η/factor η)^4)
theorem eventCharge_pos (v : η ≠ 0) (j : 0 < b) (u : a ≠ 0) : 0 < eventCharge a η b := by
  have l := factor_pos η
  unfold eventCharge
  positivity

include s h k g h₀ h₁

theorem event_cost {m : ℕ} [NeZero m] (M : Meter m (Window d)) (f : permitted r a φ ψ P M)
    (l : ZMod m) (x z y : ZMod d) (ne : x ≠ z)
    (e : b*factor η/5 - ε ≤ |impact (left P d) (right P d) η x z y b M l|) :
    eventCharge a η b ≤ ε * width r p a := by
  have q := e.trans (event r p a φ ψ P s h k M f η l x z y ne h₀ h₁ g)
  rw [binaryLoss,mul_sub,mul_one,← mul_div_assoc] at q
  rw [← div_le_iff₀ (width_pos r p a g),eventCharge]
  linarith only [q]

include t
theorem guess_cost (y : ZMod d)
    (e : Flag.optimum d η b - ε ≤ Flag.guess Q η (left P d) (right P d) y b) :
    charge a η d b ≤ ε * width r p a := by
  have q := e.trans (guessing r p a φ ψ P s h k Q t η g h₀ h₁ y)
  rw [← div_le_iff₀ (width_pos r p a g)]
  rw [loss] at q
  linarith only [q]

end ClockNetwork.Apparatus
