import Formal.ClockLampProfileThin

/-!
A profile records the differences of the joint probabilities
for a lit lamp in chronological bins. The full score bound
is a variation bound on every such profile.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]
variable {a d z ε : ℝ} {n : ℕ}
open Stationary LampFrame
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable (R : Rule levels a A)

def Allowed (p : ℝ) (x : Fin (n+1) → ℝ) :=
  ∑ i, x i = 0 ∧ amount x ≤ p

def Has (a z d q : ℝ) (x : Fin (n+1) → ℝ) :=
  ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A) (g : A → Fin (n+1)),
    Fintype.card A ≤ 745+n ∧ Function.Injective R.time ∧
    Separated R g z d ∧ collect g (LampCut.delta B W R) = x ∧
    q < amount (LampCut.delta B W R)

theorem score (R : Rule levels a A) :
    LampCut.optimum B W R = 1/2+amount (LampCut.delta B W R) := rfl

variable (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) (p : Sharp P)
include f s c p
theorem upper {u : ℝ} (b' : 1/2+u ∈ upperBounds (unrestricted B W a)) :
    amount (LampCut.delta B W R) ≤ u := by
  have t : LampCut.optimum B W R ≤ 1/2+u :=
    b' ⟨A,_,R,(LampCut.full B W s p f c R).1⟩
  rw [LampProfile.score] at t
  exact le_of_add_le_add_left t

theorem necessary {u : ℝ} (b' : 1/2+u ∈ upperBounds (unrestricted B W a))
    (g : A → Fin (n+1)) : Allowed u (collect g (LampCut.delta B W R)) :=
  ⟨(preserves _ _).trans (blind B W s R),
    (decreases _ _).trans (LampProfile.upper B W R f s c p b')⟩

end ClockNetwork.LampProfile
