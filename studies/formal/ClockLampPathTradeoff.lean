import Formal.ClockLampPathTwo

/-!
Two opposite rules at arbitrary cuts of the same schedule
share a single advantage budget. Every nonnegative split
strictly below the bound can be implemented exactly.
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
variable (f : SymmetricOp F) (s : SymmetricOp K) (c : Commute F K) (p : Sharp P)
include f s c p

theorem spread (H : 1/2+u ∈ upperBounds (unrestricted B W a)) (R : Rule levels a A)
    (x y : ℝ) : |LampCut.bias B W R x - LampCut.bias B W R y| ≤ u := by
  have h (l r : ℝ) (e : l ≤ r) : |LampCut.bias B W R l - LampCut.bias B W R r| ≤ u :=
    (jump _).trans (LampPath.necessary B W f s c p H R (sorted e))
  rcases le_total x y with l|l
  · exact h x y l
  exact (abs_sub_comm _ _).trans_le (h y x l)

theorem tradeoff (H : 1/2+u ∈ upperBounds (unrestricted B W a)) (R : Rule levels a A)
    (x y : ℝ) : accuracy B W R true x + accuracy B W R false y ≤ 1+u := by
  have b' := (abs_le.mp (spread B W f s c p H R x y)).2
  rw [direct B W s p,LampCut.reverse B W s p]
  linarith

theorem split (H : IsLUB (unrestricted B W a) (1/2+u)) (h : a ≠ 0) (z : ℝ) (m : 0 ≤ d)
    (e : q < u) {l r : ℝ} (x : 0 ≤ l) (y : 0 ≤ r) (t : l+r < u) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A) (θ τ : ℝ),
      Fintype.card A ≤ 747 ∧ Function.Injective R.time ∧
      θ+2*d < τ ∧ Margin R θ z d ∧ Margin R τ z d ∧
      accuracy B W R true θ = 1/2+l ∧ accuracy B W R false τ = 1/2+r ∧
      1/2+q < LampCut.optimum B W R := by
  obtain ⟨A,i,R,o,k,v,_,w,r',g,b'⟩ := LampPath.interior B W f s c p H h z m
    ((reversal x y).trans_lt t) e
  refine ⟨A,i,R,o 0,o 1,k,v,w 0 1 (by decide),r' 0,r' 1,?_,?_,?_⟩
  · rw [direct B W s p,g]
    rfl
  · rw [LampCut.reverse B W s p,g]
    change 1/2 - -r = _
    ring
  rw [LampProfile.score]
  exact add_lt_add_left b' _

end ClockNetwork.LampPath
