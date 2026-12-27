import Formal.ClockWalkReturnsDimension

/-!
Pick any actual route to each position. Travel there, cross a single link, and return by the chosen route to the other end. Only these closed walks need to be checked.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkReturns
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open WalkProbe (Bit Qubit act Probe home Reduced)
open scoped Matrix ComplexConjugate
variable {V E D X : Type} {r x y : V} {a b : E} {u v : List E}
variable {F : E → D → D} {z : D} {M : E → Mat Bit} {n : ℕ}
variable {G : V → E → V → Prop}
open WalkClock

open FreeClock
variable {z₀ : Qubit}

variable {W : V → List E}

def circuit (W : V → List E) (x : V) (a : E) (y : V) :=
  (W y).reverse ++ a :: W x

theorem closes (s : Undirected G) (w : ∀ x, Walk G r x (W x)) (g : G x a y) :
    Walk G r r (circuit W x a y) :=
  joinWalk ((w x).step g) (turn s (w y))

theorem opposite (W : V → List E) (x : V) (a : E) (y : V) :
    circuit W y a x = (circuit W x a y).reverse := by
  simp [circuit]

theorem gluing (p : Probe M n) :
    productOf M (circuit W x a y) *ᵥ z₀ = z₀ ↔
      productOf M (W y) *ᵥ z₀ = M a *ᵥ (productOf M (W x) *ᵥ z₀) := by
  have h := sends (controls p) (W y)
  rw [circuit,FreeClock.append,reversal (controls p),FreeClock.step,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  constructor
  · intro d
    have e := congrArg ((productOf M (W y)) *ᵥ ·) d.symm
    dsimp only at e
    rw [Matrix.mulVec_mulVec,inverse h,start_value] at e
    exact e
  intro d
  unfold BasisChange at h
  rw [← d,Matrix.mulVec_mulVec,h,start_value]

def Pass (G : V → E → V → Prop) (W : V → List E) (M : E → Mat Bit) (z : Qubit) :=
  ∀ ⦃x i y⦄, G x i y → productOf M (circuit W x i y) *ᵥ z = z

theorem fundamental (p : Probe M n) (s : Undirected G) (w : ∀ x, Walk G r x (W x))
    (start : W r = []) : Pass G W M z₀ ↔ Invariant G M r z₀ := by
  refine ⟨fun h => ?_,fun h _ _ _ g => h (closes s w g)⟩
  have a (x : V) (u : List E) (j : Walk G r x u) :
      productOf M (W x) *ᵥ z₀ = productOf M u *ᵥ z₀ := by
    induction j with
    | start => rw [start]
    | step _ g ih =>
      rw [(gluing p).mp (h g),ih,FreeClock.step,← Matrix.mulVec_mulVec]
  intro u b
  rw [← a _ _ b,start,nil,start_value]

end ClockNetwork.WalkReturns
