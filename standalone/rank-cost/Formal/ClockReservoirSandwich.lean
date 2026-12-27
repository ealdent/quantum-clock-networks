import Formal.ClockReservoirPrices

/-!
The minimal reference variance has matching inverse
error bounds for guessing and for binary contrast.
Both games use the original clock histories and scores.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Flag
variable (a : ℝ) (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G)
variable (η : ℝ) (x z y : ZMod d) {b : ℝ} (h : 0 ≤ b) (k : b ≤ 1)
variable (u : 0 ≤ η) (v : η ≤ 1)
variable (ε : ℝ) (i : 0 < ε) (j : ε ≤ 1)
variable (p : Offset.Top) (f : weight φ = 1) (l : weight ψ = 1) (g : a ≠ 0)

def nearGuess (b : ℝ) (Q : Meter d (Window d)) :=
  Flag.optimum d η b - ε ≤ Flag.guess Q η (left P d) (right P d) y b
def nearEvent (b : ℝ) (Q : Meter 2 (Window d)) :=
  b*Flag.factor η/5 - ε ≤ |impact (left P d) (right P d) η x z y b Q 0|
def guessCost (b : ℝ) := sInf (prices a φ ψ P (nearGuess P η y ε b))
def eventCost (b : ℝ) := sInf (prices a φ ψ P (nearEvent P η x z y ε b))

include s h k u v i j f l g
theorem guess_bounds :
    charge a η d b / ε - (a*p.level/2)^2 ≤ guessCost a φ ψ P η y ε b ∧
      guessCost a φ ψ P η y ε b ≤ ceilingCost a φ ψ P s d / ε := by
  obtain ⟨r,c,Q,w,e⟩ := finite_guess a φ ψ P s η y h k u v ε i j
  exact sandwich a φ ψ P (nearGuess P η y ε b) p ε _ _ i
    ⟨_,feasible a φ ψ P _ r Q w e,c⟩
    (fun _ _ r M t q => guess_cost r p a φ ψ P s f l M t η g h k y q)

theorem event_bounds (ne : x ≠ z) :
    eventCharge a η b / ε - (a*p.level/2)^2 ≤ eventCost a φ ψ P η x z y ε b ∧
      eventCost a φ ψ P η x z y ε b ≤ ceilingCost a φ ψ P s 2 / ε := by
  obtain ⟨r,c,Q,w,e⟩ := finite_event a φ ψ P s η x z y h k u v ε i j ne
  exact sandwich a φ ψ P (nearEvent P η x z y ε b) p ε _ _ i
    ⟨_,feasible a φ ψ P _ r Q w e,c⟩
    (fun _ _ r M t q => event_cost r p a φ ψ P s f l η g h k M t 0 x z y ne q)

end ClockNetwork.Reservoir
