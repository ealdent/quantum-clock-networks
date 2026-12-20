import Formal.ClockLampPathPlace

/-!
A trace specifies signed cutoff biases in increasing order.
The variation cap holds for every monotone family of cuts,
without restrictions on spacing or number of labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampPath
open Readout Resonance Register Offset Apparatus Grouped

open LampProfile LampCut LampOrbit LampLimit FiniteDial Spectrum Storage
variable {n : ℕ} {A : Type} [Fintype A] {a d z : ℝ}
open Stationary
variable {X : Type} [Fintype X] {F K P : Operator X} {b : ℝ}
variable (B : Bands K levels) (W : HiddenBit.Twins F K P b)
variable {u q : ℝ}

def follows (a z d q : ℝ) (y : Fin n → ℝ) :=
  ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A) (θ : Fin n → ℝ),
    Fintype.card A ≤ 745+n ∧ Function.Injective R.time ∧
    (∀ i, R.time i < z) ∧ Spaced θ d ∧ (∀ j, Margin R (θ j) z d) ∧
    (∀ j, LampCut.bias B W R (θ j) = y j) ∧
    q < amount (LampCut.delta B W R)

theorem ordered {θ : Fin n → ℝ} (j : Spaced θ d) (p : 0 ≤ d) : StrictMono θ :=
  fun i k t => by linarith only [j i k t,p]

theorem graph (R : Rule levels a A) {θ : Fin n → ℝ} {g : A → Fin (n+1)}
    (m : Crosses R.time g θ) :
    path (LampProfile.collect g (LampCut.delta B W R)) =
      fun j => LampCut.bias B W R (θ j) :=
  funext fun j => partial_sum m _ j

variable (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) (p : Sharp P)
include f s c p

theorem necessary (H : 1/2+u ∈ upperBounds (unrestricted B W a)) (R : Rule levels a A)
    {θ : Fin n → ℝ} (h : Monotone θ) :
    amount (step (fun j => LampCut.bias B W R (θ j))) ≤ u := by
  obtain ⟨g,t⟩ := locate R.time h
  have k := LampProfile.necessary B W R f s c p H g
  rw [← graph B W R t,LampPath.recover k.1]
  exact k.2

end ClockNetwork.LampPath
